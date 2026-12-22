module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Ramified

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Modular Coset Representatives and Laurent `q`-Expansions

Coset decomposition of primitive `2 × 2` integer matrices of determinant `m`, the modular
polynomial factors `∏ (X - j(σ_t • τ))`, and integrality of their Laurent `q`-expansion
coefficients via cyclotomic Galois invariance.

## Main declarations

* `TauCeti.ModularForm.IsPrimitiveMatrix`, `TauCeti.ModularForm.matToGL`,
  `TauCeti.ModularForm.cosetReps`, `TauCeti.ModularForm.cosetMatrix`,
  `TauCeti.ModularForm.existsUnique_cosetRep`, `TauCeti.ModularForm.upperTriAct`.
* `TauCeti.ModularForm.modPolyAt`, `TauCeti.ModularForm.modPolyCoeff`,
  `TauCeti.ModularForm.modPolyCoeff_smul_SL2Z`,
  `TauCeti.ModularForm.meromorphicAt_cuspFunction_modPolyCoeff`.
* `TauCeti.ModularForm.twistLaurent`, `TauCeti.ModularForm.twistExpand`,
  `TauCeti.ModularForm.jLaurentZ`, `TauCeti.ModularForm.formalModPoly`,
  `TauCeti.ModularForm.laurentQExpansion_modPolyCoeff_mem_int_range`.
-/

public section

open Complex Filter HahnSeries Matrix Polynomial Topology UpperHalfPlane
open scoped Manifold MatrixGroups PowerSeries

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti.ModularForm

/-! ### 1. Primitive integer matrices and `SL(2, ℤ)`-coset decomposition -/

/-- A `2 × 2` integer matrix is primitive when the greatest common divisor of its four entries is
`1`. -/
def IsPrimitiveMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Int.gcd (Int.gcd (M 0 0) (M 0 1)) (Int.gcd (M 1 0) (M 1 1)) = 1

/-- Characterization of matrix primitivity by universal coprimality of all four entries. -/
theorem isPrimitiveMatrix_iff_forall_dvd (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsPrimitiveMatrix M ↔
      ∀ d : ℕ, (d : ℤ) ∣ M 0 0 → (d : ℤ) ∣ M 0 1 → (d : ℤ) ∣ M 1 0 → (d : ℤ) ∣ M 1 1 →
        d = 1 := by
  rw [IsPrimitiveMatrix]
  constructor
  · intro h d h00 h01 h10 h11
    have h1 : d ∣ Int.gcd (M 0 0) (M 0 1) := Int.dvd_gcd h00 h01
    have h2 : d ∣ Int.gcd (M 1 0) (M 1 1) := Int.dvd_gcd h10 h11
    have h3 : d ∣ Int.gcd (Int.gcd (M 0 0) (M 0 1)) (Int.gcd (M 1 0) (M 1 1)) :=
      Int.dvd_gcd (Int.ofNat_dvd.mpr h1) (Int.ofNat_dvd.mpr h2)
    rw [h] at h3
    exact Nat.eq_one_of_dvd_one h3
  · intro h
    set g := Int.gcd (Int.gcd (M 0 0) (M 0 1)) (Int.gcd (M 1 0) (M 1 1))
    have hg1 : (g : ℤ) ∣ (Int.gcd (M 0 0) (M 0 1) : ℤ) := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (Int.gcd (M 1 0) (M 1 1) : ℤ) := Int.gcd_dvd_right _ _
    exact h g (hg1.trans (Int.gcd_dvd_left _ _)) (hg1.trans (Int.gcd_dvd_right _ _))
      (hg2.trans (Int.gcd_dvd_left _ _)) (hg2.trans (Int.gcd_dvd_right _ _))

private theorem sl_coe_mul (γ₁ γ₂ : SL(2, ℤ)) :
    ((γ₁ * γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

private theorem sl_coe_one :
    ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
  rfl

private theorem sl_det_coe (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 :=
  γ.property

private theorem dvd_entries_mul_left (A B : Matrix (Fin 2) (Fin 2) ℤ) {d : ℤ}
    (h00 : d ∣ B 0 0) (h01 : d ∣ B 0 1) (h10 : d ∣ B 1 0) (h11 : d ∣ B 1 1) :
    d ∣ (A * B) 0 0 ∧ d ∣ (A * B) 0 1 ∧ d ∣ (A * B) 1 0 ∧ d ∣ (A * B) 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · exact dvd_add (dvd_mul_of_dvd_right h00 _) (dvd_mul_of_dvd_right h10 _)
  · exact dvd_add (dvd_mul_of_dvd_right h01 _) (dvd_mul_of_dvd_right h11 _)
  · exact dvd_add (dvd_mul_of_dvd_right h00 _) (dvd_mul_of_dvd_right h10 _)
  · exact dvd_add (dvd_mul_of_dvd_right h01 _) (dvd_mul_of_dvd_right h11 _)

private theorem dvd_entries_mul_right (A B : Matrix (Fin 2) (Fin 2) ℤ) {d : ℤ}
    (h00 : d ∣ A 0 0) (h01 : d ∣ A 0 1) (h10 : d ∣ A 1 0) (h11 : d ∣ A 1 1) :
    d ∣ (A * B) 0 0 ∧ d ∣ (A * B) 0 1 ∧ d ∣ (A * B) 1 0 ∧ d ∣ (A * B) 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · exact dvd_add (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
  · exact dvd_add (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
  · exact dvd_add (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_left h11 _)
  · exact dvd_add (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_left h11 _)

/-- Left multiplication by an element of `SL(2, ℤ)` preserves matrix primitivity. -/
theorem isPrimitiveMatrix_mul_left_iff (γ : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsPrimitiveMatrix ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) ↔ IsPrimitiveMatrix M := by
  rw [isPrimitiveMatrix_iff_forall_dvd, isPrimitiveMatrix_iff_forall_dvd]
  constructor
  · intro h d h00 h01 h10 h11
    obtain ⟨a00, a01, a10, a11⟩ :=
      dvd_entries_mul_left (γ : Matrix (Fin 2) (Fin 2) ℤ) M h00 h01 h10 h11
    exact h d a00 a01 a10 a11
  · intro h d h00 h01 h10 h11
    obtain ⟨a00, a01, a10, a11⟩ :=
      dvd_entries_mul_left ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) h00 h01 h10 h11
    have hinv : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M) = M := by
      rw [← Matrix.mul_assoc, ← sl_coe_mul, inv_mul_cancel, sl_coe_one, Matrix.one_mul]
    rw [hinv] at a00 a01 a10 a11
    exact h d a00 a01 a10 a11

/-- Right multiplication by an element of `SL(2, ℤ)` preserves matrix primitivity. -/
theorem isPrimitiveMatrix_mul_right_iff (M : Matrix (Fin 2) (Fin 2) ℤ) (γ : SL(2, ℤ)) :
    IsPrimitiveMatrix (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) ↔ IsPrimitiveMatrix M := by
  rw [isPrimitiveMatrix_iff_forall_dvd, isPrimitiveMatrix_iff_forall_dvd]
  constructor
  · intro h d h00 h01 h10 h11
    obtain ⟨a00, a01, a10, a11⟩ :=
      dvd_entries_mul_right M (γ : Matrix (Fin 2) (Fin 2) ℤ) h00 h01 h10 h11
    exact h d a00 a01 a10 a11
  · intro h d h00 h01 h10 h11
    obtain ⟨a00, a01, a10, a11⟩ :=
      dvd_entries_mul_right (M * (γ : Matrix (Fin 2) (Fin 2) ℤ))
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) h00 h01 h10 h11
    have hinv : (M * (γ : Matrix (Fin 2) (Fin 2) ℤ)) *
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M := by
      rw [Matrix.mul_assoc, ← sl_coe_mul, mul_inv_cancel, sl_coe_one, Matrix.mul_one]
    rw [hinv] at a00 a01 a10 a11
    exact h d a00 a01 a10 a11

/-- Every `2 × 2` integer matrix whose determinant is a rational prime is primitive. -/
theorem isPrimitiveMatrix_of_det_prime {M : Matrix (Fin 2) (Fin 2) ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : M.det = p) : IsPrimitiveMatrix M := by
  rw [isPrimitiveMatrix_iff_forall_dvd]
  intro d h00 h01 h10 h11
  have hd2 : (d : ℤ) * d ∣ M.det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub (mul_dvd_mul h00 h11) (mul_dvd_mul h01 h10)
  rw [hdet] at hd2
  have hd2n : d * d ∣ p := Int.ofNat_dvd.mp (by exact_mod_cast hd2)
  rcases hp.eq_one_or_self_of_dvd d (dvd_of_mul_right_dvd hd2n) with h1 | rfl
  · exact h1
  · exfalso
    have hle := Nat.le_of_dvd hp.pos hd2n
    nlinarith [hp.two_le]

/-- View an integer `2 × 2` matrix of positive determinant as an element of `GL(2, ℝ)`. -/
noncomputable def matToGL (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.castRingHom ℝ)) (by
    change ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    simp only [eq_intCast]
    exact_mod_cast hM.ne')

/-- Underlying real matrix of `matToGL M hM`. -/
@[simp]
theorem coe_matToGL (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) :
    ((matToGL M hM : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.castRingHom ℝ) := by
  rfl

/-- Positivity of the determinant of `matToGL M hM` in `ℝ`. -/
theorem det_matToGL_pos (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) :
    0 < (matToGL M hM).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_matToGL]
  change 0 < ((Int.castRingHom ℝ).mapMatrix M).det
  rw [← RingHom.map_det]
  simp only [eq_intCast]
  exact_mod_cast hM

/-- Multiplicativity of `matToGL` with respect to matrix multiplication. -/
theorem matToGL_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) (h₁ : 0 < M₁.det) (h₂ : 0 < M₂.det) :
    matToGL (M₁ * M₂) (by rw [Matrix.det_mul]; exact mul_pos h₁ h₂) =
      matToGL M₁ h₁ * matToGL M₂ h₂ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Restriction of `matToGL` to `SL(2, ℤ)` agrees with `Matrix.SpecialLinearGroup.mapGL ℝ`. -/
theorem matToGL_sl (γ : SL(2, ℤ)) :
    matToGL (γ : Matrix (Fin 2) (Fin 2) ℤ) (by simp) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- Compatibility of `matToGL (γ * M)` with the left `SL(2, ℤ)` action on `ℍ`. -/
@[simp]
theorem matToGL_sl_mul_smul (γ : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det)
    (τ : ℍ) :
    matToGL ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M)
        (by rw [Matrix.det_mul, sl_det_coe, one_mul]; exact hM) • τ =
      γ • (matToGL M hM • τ) := by
  rw [matToGL_mul _ _ (by simp) hM, matToGL_sl, mul_smul, MulAction.compHom_smul_def]

/-- Compatibility of `matToGL (M * γ)` with the right `SL(2, ℤ)` action on `ℍ`. -/
@[simp]
theorem matToGL_mul_sl_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) (γ : SL(2, ℤ))
    (τ : ℍ) :
    matToGL (M * (γ : Matrix (Fin 2) (Fin 2) ℤ))
        (by rw [Matrix.det_mul, sl_det_coe, mul_one]; exact hM) • τ =
      matToGL M hM • (γ • τ) := by
  rw [matToGL_mul _ _ hM (by simp), matToGL_sl, mul_smul, MulAction.compHom_smul_def]

/-- Upper-triangular primitive `SL(2, ℤ)`-coset representatives of determinant `m`, indexed by
`(a, b)` with `a ∣ m`, `b < m / a`, and `gcd(a, b, m / a) = 1`. -/
def cosetReps (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Nat.divisors m) ×ˢ (Finset.range m)).filter
    fun t ↦ t.2 < m / t.1 ∧ Nat.gcd (Nat.gcd t.1 t.2) (m / t.1) = 1

/-- Membership characterization for `cosetReps m`. -/
theorem mem_cosetReps {m : ℕ} {t : ℕ × ℕ} :
    t ∈ cosetReps m ↔
      t.1 ∣ m ∧ m ≠ 0 ∧ t.2 < m / t.1 ∧ Nat.gcd (Nat.gcd t.1 t.2) (m / t.1) = 1 := by
  simp only [cosetReps, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hdvd, hm0⟩, _⟩, hlt, hgcd⟩
    exact ⟨hdvd, hm0, hlt, hgcd⟩
  · rintro ⟨hdvd, hm0, hlt, hgcd⟩
    refine ⟨⟨⟨hdvd, hm0⟩, hlt.trans_le (Nat.div_le_self m t.1)⟩, hlt, hgcd⟩

/-- The first coordinate `t.1` of any representative `t ∈ cosetReps m` is positive. -/
theorem cosetReps_pos_a {m : ℕ} {t : ℕ × ℕ} (ht : t ∈ cosetReps m) : 0 < t.1 := by
  obtain ⟨hdvd, hm0, _, _⟩ := mem_cosetReps.mp ht
  exact Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0)

/-- The complementary divisor `m / t.1` of any representative `t ∈ cosetReps m` is positive. -/
theorem cosetReps_pos_d {m : ℕ} {t : ℕ × ℕ} (ht : t ∈ cosetReps m) : 0 < m / t.1 := by
  obtain ⟨_, _, hlt, _⟩ := mem_cosetReps.mp ht
  omega

private theorem cosetReps_a_mul_d {m : ℕ} {t : ℕ × ℕ} (ht : t ∈ cosetReps m) :
    t.1 * (m / t.1) = m :=
  Nat.mul_div_cancel' (mem_cosetReps.mp ht).1

/-- The upper-triangular integer matrix `!![a, b; 0, m / a]` attached to `t = (a, b)`. -/
def cosetMatrix (m : ℕ) (t : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(t.1 : ℤ), (t.2 : ℤ); 0, ((m / t.1 : ℕ) : ℤ)]

/-- Every coset matrix `cosetMatrix m t` (`t ∈ cosetReps m`) has determinant `m`. -/
theorem det_cosetMatrix {m : ℕ} {t : ℕ × ℕ} (ht : t ∈ cosetReps m) :
    (cosetMatrix m t).det = m := by
  simp only [cosetMatrix, Matrix.det_fin_two_of, mul_zero, sub_zero]
  exact_mod_cast cosetReps_a_mul_d ht

/-- Every coset matrix `cosetMatrix m t` (`t ∈ cosetReps m`) is primitive. -/
theorem isPrimitiveMatrix_cosetMatrix {m : ℕ} {t : ℕ × ℕ} (ht : t ∈ cosetReps m) :
    IsPrimitiveMatrix (cosetMatrix m t) := by
  rw [IsPrimitiveMatrix, cosetMatrix]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.gcd_zero_left, Int.natAbs_natCast, Int.gcd_natCast_natCast]
  exact (mem_cosetReps.mp ht).2.2.2

/-- Coset decomposition for primitive `2 × 2` integer matrices of positive determinant `m`. -/
theorem existsUnique_cosetRep {m : ℕ} (hm : 0 < m) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = m) (hprim : IsPrimitiveMatrix M) :
    ∃! t : ℕ × ℕ, t ∈ cosetReps m ∧
      ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m t = M := by
  have hex : ∃ t ∈ cosetReps m,
      ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m t = M := by
    set g : ℕ := Int.gcd (M 0 0) (M 1 0)
    have hg0 : g ≠ 0 := by
      intro h0
      have h00 : M 0 0 = 0 := (Int.gcd_eq_zero_iff.mp h0).1
      have h10 : M 1 0 = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      rw [Matrix.det_fin_two, h00, h10] at hdet
      simp only [zero_mul, mul_zero, sub_self] at hdet
      omega
    have hgpos : (0 : ℤ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
    obtain ⟨u, hu⟩ : (g : ℤ) ∣ M 0 0 := Int.gcd_dvd_left _ _
    obtain ⟨v, hv⟩ : (g : ℤ) ∣ M 1 0 := Int.gcd_dvd_right _ _
    have hbez : (g : ℤ) = M 0 0 * Int.gcdA (M 0 0) (M 1 0) +
        M 1 0 * Int.gcdB (M 0 0) (M 1 0) := Int.gcd_eq_gcd_ab (M 0 0) (M 1 0)
    set r : ℤ := Int.gcdA (M 0 0) (M 1 0)
    set s : ℤ := Int.gcdB (M 0 0) (M 1 0)
    have hurvs : u * r + v * s = 1 := by
      apply mul_left_cancel₀ hgpos.ne'
      rw [hu, hv] at hbez
      linear_combination -hbez
    let γ₀ : SL(2, ℤ) :=
      ⟨!![u, -s; v, r], by simp [Matrix.det_fin_two_of]; linear_combination hurvs⟩
    let N : Matrix (Fin 2) (Fin 2) ℤ := ((γ₀⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M
    have hγ₀inv : ((γ₀⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![r, s; -v, u] := by
      have h1 : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) *
          ((γ₀⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
        rw [← sl_coe_mul, mul_inv_cancel, sl_coe_one]
      have h2 := congrArg (fun X ↦ !![r, s; -v, u] * X) h1
      have hmul' : !![r, s; -v, u] * (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) =
          (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [γ₀, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination hurvs
        · ring
        · ring
        · linear_combination hurvs
      rw [← Matrix.mul_assoc, hmul', Matrix.one_mul, Matrix.mul_one] at h2
      exact h2
    have hN00 : N 0 0 = g := by
      simp only [N, hγ₀inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hbez
    have hN10 : N 1 0 = 0 := by
      simp only [N, hγ₀inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hu, hv]; ring
    have hNdet : N.det = m := by
      simp only [N, Matrix.det_mul, sl_det_coe, one_mul, hdet]
    have hgd : (g : ℤ) * N 1 1 = m := by
      rw [Matrix.det_fin_two, hN00, hN10, mul_zero, sub_zero] at hNdet
      exact hNdet
    have hN11_pos : 0 < N 1 1 := by nlinarith
    set d : ℕ := (N 1 1).toNat
    have hd_coe : (d : ℤ) = N 1 1 := Int.toNat_of_nonneg hN11_pos.le
    have hgd_nat : g * d = m := by
      have : ((g * d : ℕ) : ℤ) = (m : ℤ) := by push_cast; rw [hd_coe, hgd]
      exact_mod_cast this
    have hg_dvd : g ∣ m := ⟨d, hgd_nat.symm⟩
    have hd_eq : m / g = d := by rw [← hgd_nat, Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hg0)]
    set q : ℤ := N 0 1 / (d : ℤ)
    set bZ : ℤ := N 0 1 % (d : ℤ)
    have hbZ_nn : 0 ≤ bZ := Int.emod_nonneg (N 0 1) (by omega)
    have hbZ_lt : bZ < d := Int.emod_lt_of_pos (N 0 1) (by omega)
    set b : ℕ := bZ.toNat
    have hb_coe : (b : ℤ) = bZ := Int.toNat_of_nonneg hbZ_nn
    have hb_lt : b < m / g := by omega
    let Tq : SL(2, ℤ) := ⟨!![1, q; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    have hfac : ((γ₀ * Tq : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m (g, b) = M := by
      rw [sl_coe_mul, Matrix.mul_assoc]
      have hinner : (Tq : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m (g, b) = N := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [Tq, cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two, hN00]
        · suffices 1 * (b : ℤ) + q * ((m / g : ℕ) : ℤ) = N 0 1 by
            simpa [Tq, cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two] using this
          have hdiv := Int.emod_add_mul_ediv (N 0 1) (d : ℤ)
          rw [hd_eq, hd_coe, hb_coe]
          dsimp only [bZ, q]
          rw [hd_coe] at hdiv ⊢
          linear_combination hdiv
        · simp [Tq, cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two, hN10]
        · simp [Tq, cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_eq, hd_coe]
      rw [hinner]
      simp only [N, ← Matrix.mul_assoc, ← sl_coe_mul, mul_inv_cancel, sl_coe_one, Matrix.one_mul]
    have hprim_c : IsPrimitiveMatrix (cosetMatrix m (g, b)) := by
      rw [← isPrimitiveMatrix_mul_left_iff (γ₀ * Tq), hfac]
      exact hprim
    have hgcd : Nat.gcd (Nat.gcd g b) (m / g) = 1 := by
      rw [IsPrimitiveMatrix, cosetMatrix] at hprim_c
      simpa [Int.gcd_zero_left, Int.natAbs_natCast, Int.gcd_natCast_natCast,
        -Int.natCast_ediv] using hprim_c
    refine ⟨(g, b), mem_cosetReps.mpr ⟨hg_dvd, hm.ne', hb_lt, hgcd⟩, γ₀ * Tq, hfac⟩
  obtain ⟨t, ht, hγ⟩ := hex
  refine ⟨t, ⟨ht, hγ⟩, ?_⟩
  rintro t' ⟨ht', γ', hγ'⟩
  obtain ⟨γ, hγ⟩ := hγ
  set δ : SL(2, ℤ) := γ⁻¹ * γ'
  have hδ : (δ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m t' = cosetMatrix m t := by
    rw [show (δ : Matrix (Fin 2) (Fin 2) ℤ) =
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ' : Matrix (Fin 2) (Fin 2) ℤ) from rfl,
      Matrix.mul_assoc, hγ', ← hγ, ← Matrix.mul_assoc, ← sl_coe_mul, inv_mul_cancel,
      sl_coe_one, Matrix.one_mul]
  have ha' : (0 : ℤ) < t'.1 := by exact_mod_cast cosetReps_pos_a ht'
  have ha : (0 : ℤ) < t.1 := by exact_mod_cast cosetReps_pos_a ht
  have h10 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * t'.1 = 0 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 1 0) hδ
    simpa [cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hδ10 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right ha'.ne'
  have hδdet : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two, hδ10, mul_zero, sub_zero] at this
    exact this
  have h00 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * t'.1 = t.1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 0 0) hδ
    simpa [cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hδ00_pos : 0 < (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by nlinarith
  have hδ00 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, hδdet⟩) with h | h <;> omega
  have ht1 : t'.1 = t.1 := by
    rw [hδ00, one_mul] at h00
    exact_mod_cast h00
  have h01 : (t'.2 : ℤ) + (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * ((m / t'.1 : ℕ) : ℤ) =
      (t.2 : ℤ) := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 0 1) hδ
    simpa [cosetMatrix, Matrix.mul_apply, Fin.sum_univ_two, hδ00] using this
  rw [ht1] at h01
  have hb : (t.2 : ℤ) < (m / t.1 : ℕ) := by exact_mod_cast (mem_cosetReps.mp ht).2.2.1
  have hb' : (t'.2 : ℤ) < (m / t.1 : ℕ) := by
    rw [← ht1]; exact_mod_cast (mem_cosetReps.mp ht').2.2.1
  have hδ01 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by nlinarith
  have ht2 : t'.2 = t.2 := by
    rw [hδ01, zero_mul, add_zero] at h01
    exact_mod_cast h01
  exact Prod.ext ht1 ht2

/-- Action of an upper-triangular matrix `!![a, b; 0, d]` (`a, d > 0`) on `ℍ`, sending
`τ ↦ (a τ + b) / d`. -/
noncomputable def upperTriAct (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) : ℍ :=
  ⟨((a : ℂ) * τ + b) / d, by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hdC : (d : ℂ) = ((d : ℝ) : ℂ) := by simp
    rw [hdC, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero]
    exact div_pos (mul_pos haR τ.im_pos) hdR⟩

/-- Coercion of `upperTriAct a b d ha hd τ` to `ℂ` equals `(a * τ + b) / d`. -/
theorem coe_upperTriAct (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    (upperTriAct a b d ha hd τ : ℂ) = ((a : ℂ) * τ + b) / d := by
  rfl

private theorem im_upperTriAct (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    (upperTriAct a b d ha hd τ).im = (a : ℝ) * τ.im / d := by
  change ((((a : ℂ) * τ + b) / d) : ℂ).im = _
  have hdC : (d : ℂ) = ((d : ℝ) : ℂ) := by simp
  rw [hdC, Complex.div_ofReal_im]
  simp

/-- Agreement of `upperTriAct` with the `GL(2, ℝ)` Möbius action of `cosetMatrix m t` on `ℍ`. -/
theorem upperTriAct_eq_matToGL {m : ℕ} (hm : 0 < m) {t : ℕ × ℕ} (ht : t ∈ cosetReps m)
    (τ : ℍ) :
    upperTriAct t.1 t.2 (m / t.1) (cosetReps_pos_a ht) (cosetReps_pos_d ht) τ =
      matToGL (cosetMatrix m t) (by rw [det_cosetMatrix ht]; exact_mod_cast hm) • τ := by
  ext
  rw [coe_upperTriAct, UpperHalfPlane.coe_smul_of_det_pos
    (det_matToGL_pos _ (by rw [det_cosetMatrix ht]; exact_mod_cast hm))]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, cosetMatrix, -Int.natCast_ediv]

/-- Holomorphicity of `τ ↦ j((a τ + b) / d)` on `ℍ` for `a, d > 0`. -/
theorem mdifferentiable_j_upperTriAct (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    MDiff (fun τ : ℍ ↦ j (upperTriAct a b d ha hd τ)) := by
  have hj : DifferentiableOn ℂ (j ∘ ofComplex) {z | 0 < z.im} :=
    mdifferentiable_iff.mp j_mdifferentiable
  intro τ
  rw [mdifferentiableAt_iff]
  have hpos : 0 < (((a : ℂ) * (τ : ℂ) + b) / d).im :=
    (upperTriAct a b d ha hd τ).im_pos
  have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ ((a : ℂ) * z + b) / d) (τ : ℂ) := by
    fun_prop
  refine DifferentiableAt.congr_of_eventuallyEq
    (((hj _ hpos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hpos)).comp (τ : ℂ) hdiff) ?_
  filter_upwards [eventuallyEq_coe_comp_ofComplex τ.im_pos] with z hz
  simp only [Function.comp_apply, id_eq] at hz ⊢
  congr 1
  ext
  have hzpos : 0 < (((a : ℂ) * z + b) / d).im := by
    rw [← hz]
    exact (upperTriAct a b d ha hd (ofComplex z)).im_pos
  rw [coe_upperTriAct, hz, ofComplex_apply_of_im_pos hzpos]

/-! ### 2. The polynomial `∏_{t ∈ C(m)} (X - j(σ_t • τ))` and its modularity -/

/-- The monic polynomial `∏_{t ∈ C(m)} (X - j(σ_t • τ)) ∈ ℂ[X]`. -/
noncomputable def modPolyAt (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ t ∈ (cosetReps m).attach,
    (Polynomial.X - Polynomial.C
      (j (upperTriAct t.val.1 t.val.2 (m / t.val.1) (cosetReps_pos_a t.property)
        (cosetReps_pos_d t.property) τ)))

/-- The `k`-th coefficient of `modPolyAt m τ`, as a function `ℍ → ℂ`. -/
noncomputable def modPolyCoeff (m : ℕ) (k : ℕ) (τ : ℍ) : ℂ :=
  (modPolyAt m τ).coeff k

private theorem modPolyAt_smul_SL2Z {m : ℕ} (hm : 0 < m) (γ : SL(2, ℤ)) (τ : ℍ) :
    modPolyAt m (γ • τ) = modPolyAt m τ := by
  classical
  have hstep : ∀ t : {x // x ∈ cosetReps m},
      ∃! t' : {x // x ∈ cosetReps m},
        ∃ δ : SL(2, ℤ),
          (δ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m t'.val =
            cosetMatrix m t.val * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    intro t
    have hdet : (cosetMatrix m t.val * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = m := by
      rw [Matrix.det_mul, det_cosetMatrix t.property, sl_det_coe, mul_one]
    have hprim : IsPrimitiveMatrix (cosetMatrix m t.val * (γ : Matrix (Fin 2) (Fin 2) ℤ)) :=
      (isPrimitiveMatrix_mul_right_iff _ γ).mpr (isPrimitiveMatrix_cosetMatrix t.property)
    obtain ⟨t', ⟨ht', hδ⟩, huniq⟩ := existsUnique_cosetRep hm hdet hprim
    exact ⟨⟨t', ht'⟩, hδ, fun s hs ↦ Subtype.ext (huniq s.val ⟨s.property, hs⟩)⟩
  let e : {x // x ∈ cosetReps m} → {x // x ∈ cosetReps m} := fun t ↦ (hstep t).choose
  have he_spec : ∀ t, ∃ δ : SL(2, ℤ),
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m (e t).val =
        cosetMatrix m t.val * (γ : Matrix (Fin 2) (Fin 2) ℤ) := fun t ↦ (hstep t).choose_spec.1
  have he_inj : Function.Injective e := by
    intro t₁ t₂ h
    obtain ⟨δ₁, hδ₁⟩ := he_spec t₁
    obtain ⟨δ₂, hδ₂⟩ := he_spec t₂
    rw [h] at hδ₁
    have hmul : (((δ₁ * δ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) * cosetMatrix m t₂.val =
        cosetMatrix m t₁.val := by
      have h1 : ((δ₁ * δ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (cosetMatrix m t₂.val * (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
          cosetMatrix m t₁.val * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [← hδ₂, ← hδ₁, sl_coe_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc _ (δ₂ : Matrix (Fin 2) (Fin 2) ℤ), ← sl_coe_mul, inv_mul_cancel,
          sl_coe_one, Matrix.one_mul]
      have h2 := congrArg (fun X ↦ X * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h1
      simpa only [Matrix.mul_assoc, ← sl_coe_mul, mul_inv_cancel, sl_coe_one,
        Matrix.mul_one] using h2
    obtain ⟨_, _, huniq⟩ := existsUnique_cosetRep hm (det_cosetMatrix t₁.property)
      (isPrimitiveMatrix_cosetMatrix t₁.property)
    have ht12 : t₂.val = t₁.val :=
      (huniq t₂.val ⟨t₂.property, δ₁ * δ₂⁻¹, hmul⟩).trans
        (huniq t₁.val ⟨t₁.property, 1, by simp⟩).symm
    exact Subtype.ext ht12.symm
  have he_bij : Function.Bijective e := Finite.injective_iff_bijective.mp he_inj
  simp only [modPolyAt]
  refine Finset.prod_bij (fun t _ ↦ e t) (fun t _ ↦ Finset.mem_attach _ _)
    (fun t₁ _ t₂ _ h ↦ he_inj h)
    (fun s _ ↦ let ⟨t, ht⟩ := he_bij.2 s; ⟨t, Finset.mem_attach _ _, ht⟩)
    (fun t _ ↦ ?_)
  obtain ⟨δ, hδ⟩ := he_spec t
  congr 2
  rw [upperTriAct_eq_matToGL hm t.property, upperTriAct_eq_matToGL hm (e t).property,
    ← matToGL_mul_sl_smul (cosetMatrix m t.val)
      (by rw [det_cosetMatrix t.property]; exact_mod_cast hm) γ τ]
  have hdet_et : 0 < (cosetMatrix m (e t).val).det := by
    rw [det_cosetMatrix (e t).property]; exact_mod_cast hm
  have heq : matToGL (cosetMatrix m t.val * (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [Matrix.det_mul, det_cosetMatrix t.property, sl_det_coe,
        mul_one]; exact_mod_cast hm) • τ =
      matToGL ((δ : Matrix (Fin 2) (Fin 2) ℤ) * cosetMatrix m (e t).val)
        (by rw [Matrix.det_mul, sl_det_coe, one_mul]; exact hdet_et) • τ := by
    congr 2
    ext i j
    simp [hδ]
  rw [heq, matToGL_sl_mul_smul, j_smul_SL2Z]

/-- Weight-`0` `SL(2, ℤ)`-invariance of each coefficient `modPolyCoeff m k` for `0 < m`. -/
theorem modPolyCoeff_smul_SL2Z {m : ℕ} (hm : 0 < m) (k : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    modPolyCoeff m k (γ • τ) = modPolyCoeff m k τ := by
  simp only [modPolyCoeff, modPolyAt_smul_SL2Z hm γ τ]

/-- Holomorphicity on `ℍ` of the `k`-th coefficient of `∏ (X - f i τ)` whenever each `f i` is
holomorphic on `ℍ`. -/
theorem mdifferentiable_prod_X_sub_C_coeff {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) (k : ℕ) :
    MDiff (fun τ : ℍ ↦ (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact mdifferentiable_const
  | insert a s ha ih =>
    have hfa : MDiff (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MDiff (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcoeff : (fun τ : ℍ ↦
        (∏ i ∈ insert a s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) =
        fun τ ↦ (if k = 0 then 0 else
            (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff (k - 1)) -
          f a τ * (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k := by
      funext τ
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    refine MDifferentiable.sub ?_ (hfa.mul (ih hfs k))
    split_ifs
    · exact mdifferentiable_const
    · exact ih hfs (k - 1)

private theorem isBoundedAtImInfty_qParam_pow_mul_j_upperTriAct {m : ℕ} (_hm : 0 < m)
    {t : ℕ × ℕ} (ht : t ∈ cosetReps m) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      𝕢 1 τ ^ m *
        j (upperTriAct t.1 t.2 (m / t.1) (cosetReps_pos_a ht) (cosetReps_pos_d ht) τ)) := by
  set a := t.1
  set b := t.2
  set d := m / t.1
  have ha : 0 < a := cosetReps_pos_a ht
  have hd : 0 < d := cosetReps_pos_d ht
  have had : a * d = m := cosetReps_a_mul_d ht
  have htend : Tendsto (fun τ : ℍ ↦ upperTriAct a b d ha hd τ) atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff]
    have hcomp : UpperHalfPlane.im ∘ (fun τ : ℍ ↦ upperTriAct a b d ha hd τ) =
        fun τ : ℍ ↦ ((a : ℝ) / d) * τ.im := by
      funext τ
      simp only [Function.comp_apply, im_upperTriAct]
      ring
    rw [hcomp]
    have hpos : (0 : ℝ) < (a : ℝ) / d := div_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
    exact Filter.Tendsto.const_mul_atTop hpos tendsto_comap
  have hqj : IsBoundedAtImInfty (fun τ : ℍ ↦
      𝕢 1 (upperTriAct a b d ha hd τ) * j (upperTriAct a b d ha hd τ)) :=
    isBoundedAtImInfty_qParam_mul_j.comp_tendsto htend
  have hrat : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ m / 𝕢 1 (upperTriAct a b d ha hd τ)) := by
    rw [isBoundedAtImInfty_iff]
    refine ⟨1, 0, fun τ _ ↦ ?_⟩
    rw [norm_div, norm_pow, Function.Periodic.norm_qParam, Function.Periodic.norm_qParam,
      UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, im_upperTriAct, div_one, div_one,
      ← Real.exp_natCast_mul, ← Real.exp_sub]
    refine Real.exp_le_one_iff.mpr ?_
    have hadR : (a : ℝ) * d = m := by exact_mod_cast had
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hle : (a : ℝ) / d ≤ m := by
      rw [div_le_iff₀ hdR, ← hadR]
      nlinarith
    have hstep : 0 ≤ ((m : ℝ) - (a : ℝ) / d) * τ.im := mul_nonneg (by linarith) τ.im_pos.le
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    have heq : (m : ℝ) * (-2 * Real.pi * τ.im) - -2 * Real.pi * ((a : ℝ) * τ.im / d) =
        -(2 * Real.pi) * (((m : ℝ) - (a : ℝ) / d) * τ.im) := by ring
    rw [heq]
    nlinarith
  have hmul : (fun τ : ℍ ↦ 𝕢 1 τ ^ m * j (upperTriAct a b d ha hd τ)) =
      (fun τ : ℍ ↦ 𝕢 1 τ ^ m / 𝕢 1 (upperTriAct a b d ha hd τ)) *
      (fun τ : ℍ ↦ 𝕢 1 (upperTriAct a b d ha hd τ) * j (upperTriAct a b d ha hd τ)) := by
    funext τ
    simp only [Pi.mul_apply]
    field_simp [Function.Periodic.qParam_ne_zero]
  rw [hmul]
  exact hrat.mul hqj

private theorem isBoundedAtImInfty_prod_X_sub_C_coeff {ι : Type*} (s : Finset ι)
    (m : ℕ) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ m * f i τ)) (k : ℕ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      𝕢 1 τ ^ (m * s.card) *
        (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    simp only [Finset.card_empty, mul_zero, pow_zero, one_mul, Finset.prod_empty]
    rw [isBoundedAtImInfty_iff]
    exact ⟨‖((1 : ℂ[X]).coeff k)‖, 0, fun _ _ ↦ le_rfl⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ m * f i τ) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hqm : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ m) := by
      rw [isBoundedAtImInfty_iff]
      refine ⟨1, 0, fun τ _ ↦ ?_⟩
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos).le
    have hfun : (fun τ : ℍ ↦
        𝕢 1 τ ^ (m * (insert a s).card) *
          (∏ i ∈ insert a s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) =
        (fun τ : ℍ ↦ 𝕢 1 τ ^ m * (𝕢 1 τ ^ (m * s.card) *
          (if k = 0 then 0 else
            (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff (k - 1)))) -
        (fun τ : ℍ ↦ (𝕢 1 τ ^ m * f a τ) * (𝕢 1 τ ^ (m * s.card) *
          (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k)) := by
      funext τ
      rw [Finset.card_insert_of_notMem ha, mul_add, mul_one, pow_add, Finset.prod_insert ha,
        sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      simp only [Pi.sub_apply]
      cases k with
      | zero => simp; ring
      | succ k' => simp [Polynomial.coeff_X_mul]; ring
    rw [hfun]
    refine (hqm.mul ?_).sub (hfa.mul (ih hfs k))
    split_ifs
    · simp only [mul_zero]
      exact Asymptotics.isBigO_zero _ _
    · exact ih hfs (k - 1)

/-- Meromorphicity of `cuspFunction h f` at `0` deduced from analyticity of the `q^N`-cleared cusp
function at `0`. -/
theorem meromorphicAt_of_analyticAt_qParam_pow_mul {h : ℝ} (hh : 0 < h) (N : ℕ)
    {f : ℍ → ℂ} (han : AnalyticAt ℂ (cuspFunction h (fun τ : ℍ ↦ 𝕢 h τ ^ N * f τ)) 0) :
    MeromorphicAt (cuspFunction h f) 0 := by
  have heq : cuspFunction h f =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction h (fun τ : ℍ ↦ 𝕢 h τ ^ N * f τ) q / q ^ N := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hh N f,
      self_mem_nhdsWithin] with q hq hq0
    rw [hq, mul_div_cancel_left₀ _ (pow_ne_zero N hq0)]
  exact (han.meromorphicAt.div ((analyticAt_id.pow N).meromorphicAt)).congr heq.symm

/-- Meromorphicity at `i∞` (`0` in the `q`-disk) of `cuspFunction 1 (modPolyCoeff m k)` for
`0 < m`. -/
theorem meromorphicAt_cuspFunction_modPolyCoeff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    MeromorphicAt (cuspFunction 1 (modPolyCoeff m k)) 0 := by
  set N := m * (cosetReps m).attach.card
  have hper : Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ ^ N * modPolyCoeff m k τ) ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have hq : 𝕢 1 ((1 : ℝ) +ᵥ τ) = 𝕢 1 τ := by
      simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one, div_one,
        mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    have hmod : modPolyCoeff m k ((1 : ℝ) +ᵥ τ) = modPolyCoeff m k τ := by
      rw [← modular_T_smul]
      exact modPolyCoeff_smul_SL2Z hm k ModularGroup.T τ
    rw [hq, hmod]
  have hmd : MDiff (fun τ : ℍ ↦ 𝕢 1 τ ^ N * modPolyCoeff m k τ) := by
    refine ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
      mdifferentiable_coe).pow N).mul ?_
    exact mdifferentiable_prod_X_sub_C_coeff _ _
      (fun t _ ↦ mdifferentiable_j_upperTriAct _ _ _ _ _) k
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ ^ N * modPolyCoeff m k τ) :=
    isBoundedAtImInfty_prod_X_sub_C_coeff _ m _
      (fun t _ ↦ isBoundedAtImInfty_qParam_pow_mul_j_upperTriAct hm t.property) k
  exact meromorphicAt_of_analyticAt_qParam_pow_mul one_pos N
    (analyticAt_cuspFunction_zero one_pos hper hmd hbdd)

/-! ### 3. Laurent `q`-expansions at period `m` and cyclotomic Galois invariance -/

/-- Twist a Laurent series `∑ aₙ Tⁿ` by a unit `u` into `∑ (uⁿ aₙ) Tⁿ`. -/
noncomputable def twistLaurent {R : Type*} [CommRing R] (u : Rˣ) (f : LaurentSeries R) :
    LaurentSeries R where
  coeff n := ((u ^ n : Rˣ) : R) * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    exact hn (by rw [h0, mul_zero])

/-- Coefficient formula for `twistLaurent u f` at index `n : ℤ`. -/
@[simp]
theorem coeff_twistLaurent {R : Type*} [CommRing R] (u : Rˣ) (f : LaurentSeries R)
    (n : ℤ) : (twistLaurent u f).coeff n = ((u ^ n : Rˣ) : R) * f.coeff n := by
  rfl

private theorem twistLaurent_one {R : Type*} [CommRing R] (f : LaurentSeries R) :
    twistLaurent (1 : Rˣ) f = f := by
  ext n
  simp

private theorem mapRingHom_twistLaurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Rˣ) (f : LaurentSeries R) :
    HahnSeries.mapRingHom φ (twistLaurent u f) =
      twistLaurent (Units.map φ.toMonoidHom u) (HahnSeries.mapRingHom φ f) := by
  ext n
  simp only [HahnSeries.coeff_mapRingHom, coeff_twistLaurent, map_mul, ← map_zpow]
  rfl

/-- Commutativity of `HahnSeries.mapRingHom φ` with `LaurentSeries.expand _ k`. -/
theorem mapRingHom_expand {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ+) (f : LaurentSeries R) :
    HahnSeries.mapRingHom φ (LaurentSeries.expand R k f) =
      LaurentSeries.expand S k (HahnSeries.mapRingHom φ f) := by
  ext n
  simp only [HahnSeries.coeff_mapRingHom]
  by_cases h : (k : ℤ) ∣ n
  · obtain ⟨r, rfl⟩ := h
    rw [LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom]
  · rw [LaurentSeries.coeff_expand_of_not_dvd k _ h, LaurentSeries.coeff_expand_of_not_dvd k _ h,
      map_zero]

/-- Twisted and expanded Laurent series `∑ (uⁿ aₙ) T^(k n)`. -/
noncomputable def twistExpand {R : Type*} [CommRing R] (u : Rˣ) (k : ℕ+)
    (f : LaurentSeries R) : LaurentSeries R :=
  LaurentSeries.expand R k (twistLaurent u f)

/-- Twisting by `1` in `twistExpand 1 k f` reduces to `LaurentSeries.expand R k f`. -/
theorem twistExpand_one {R : Type*} [CommRing R] (k : ℕ+) (f : LaurentSeries R) :
    twistExpand (1 : Rˣ) k f = LaurentSeries.expand R k f := by
  simp [twistExpand, twistLaurent_one]

private theorem mapRingHom_twistExpand {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Rˣ) (k : ℕ+) (f : LaurentSeries R) :
    HahnSeries.mapRingHom φ (twistExpand u k f) =
      twistExpand (Units.map φ.toMonoidHom u) k (HahnSeries.mapRingHom φ f) := by
  rw [twistExpand, mapRingHom_expand, mapRingHom_twistLaurent, twistExpand]

/-- The integral Laurent `q`-expansion of `j` as an element of `LaurentSeries ℤ`. -/
noncomputable def jLaurentZ : LaurentSeries ℤ where
  coeff n := (exists_laurentQExpansion_j_coeff_eq_intCast n).choose
  isPWO_support' := (UpperHalfPlane.laurentQExpansion 1 j).isPWO_support.mono fun n hn ↦ by
    simp only [Function.mem_support, ne_eq] at hn
    rw [HahnSeries.mem_support, (exists_laurentQExpansion_j_coeff_eq_intCast n).choose_spec]
    exact_mod_cast hn

/-- Mapping `jLaurentZ` along `ℤ →+* ℂ` recovers `UpperHalfPlane.laurentQExpansion 1 j`. -/
theorem mapRingHom_jLaurentZ :
    HahnSeries.mapRingHom (Int.castRingHom ℂ) jLaurentZ = UpperHalfPlane.laurentQExpansion 1 j := by
  ext n
  simpa [jLaurentZ] using (exists_laurentQExpansion_j_coeff_eq_intCast n).choose_spec.symm

/-- Vanishing of `jLaurentZ.coeff n` for all `n < -1`. -/
theorem jLaurentZ_coeff_of_lt {n : ℤ} (hn : n < -1) : jLaurentZ.coeff n = 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_zero,
    show (jLaurentZ.coeff n : ℂ) = (UpperHalfPlane.laurentQExpansion 1 j).coeff n from
      (exists_laurentQExpansion_j_coeff_eq_intCast n).choose_spec.symm]
  have hord := orderTop_laurentQExpansion_j
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hord]; exact WithTop.coe_lt_coe.mpr hn)

/-- The `q⁻¹` coefficient of `jLaurentZ` equals `1`. -/
theorem jLaurentZ_coeff_neg_one : jLaurentZ.coeff (-1) = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_one,
    show (jLaurentZ.coeff (-1) : ℂ) = (UpperHalfPlane.laurentQExpansion 1 j).coeff (-1) from
      (exists_laurentQExpansion_j_coeff_eq_intCast (-1)).choose_spec.symm]
  exact laurentQExpansion_j_coeff_neg_one

/-- `qParam 1 ((a τ + b) / d) = ζ_m ^ (a * b) * (qParam m τ) ^ (a ^ 2)` when `a * d = m`. -/
private theorem qParam_one_upperTriAct {m : ℕ} (hm : 0 < m) {t : ℕ × ℕ} (ht : t ∈ cosetReps m)
    (τ : ℍ) :
    𝕢 1 (upperTriAct t.1 t.2 (m / t.1) (cosetReps_pos_a ht) (cosetReps_pos_d ht) τ) =
      Complex.exp (2 * Real.pi * Complex.I / m) ^ (t.1 * t.2) *
        𝕢 (m : ℝ) τ ^ (t.1 ^ 2) := by
  have had : (t.1 : ℂ) * ((m / t.1 : ℕ) : ℂ) = (m : ℂ) := by
    exact_mod_cast cosetReps_a_mul_d ht
  have ha0 : (t.1 : ℂ) ≠ 0 := by exact_mod_cast (cosetReps_pos_a ht).ne'
  have hd0 : ((m / t.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (cosetReps_pos_d ht).ne'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Function.Periodic.qParam, coe_upperTriAct, Complex.ofReal_one, Complex.ofReal_natCast,
    div_one, ← exp_natCast_mul, ← Complex.exp_add]
  congr 1
  field_simp [ha0, hd0, hm0]
  push_cast
  rw [← had]
  ring

/-- Helper `ℕ+` for `a ^ 2`. -/
private def pnatSq (a : ℕ) (ha : 0 < a) : ℕ+ :=
  ⟨a ^ 2, pow_pos ha 2⟩

/-- The cusp function of `τ ↦ j(σ_t • τ)` at period `m` is meromorphic at `0` and has Laurent
`q`-expansion `twistExpand (ζ_m ^ (a * b)) (a ^ 2) (laurentQExpansion 1 j)`. -/
theorem meromorphicAt_and_laurentQExpansion_j_upperTriAct {m : ℕ} (hm : 0 < m)
    {t : ℕ × ℕ} (ht : t ∈ cosetReps m) :
    let f : ℍ → ℂ := fun τ ↦
      j (upperTriAct t.1 t.2 (m / t.1) (cosetReps_pos_a ht) (cosetReps_pos_d ht) τ)
    let ζu : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / m)) (Complex.exp_ne_zero _)
    MeromorphicAt (cuspFunction (m : ℝ) f) 0 ∧
      UpperHalfPlane.laurentQExpansion (m : ℝ) f =
        twistExpand (ζu ^ (t.1 * t.2)) (⟨t.1 ^ 2, pow_pos (cosetReps_pos_a ht) 2⟩ : ℕ+)
          (UpperHalfPlane.laurentQExpansion 1 j) := by
  intro f ζu
  set a := t.1
  set b := t.2
  set d := m / t.1
  have ha : 0 < a := cosetReps_pos_a ht
  have hd : 0 < d := cosetReps_pos_d ht
  have had : a * d = m := cosetReps_a_mul_d ht
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set k : ℕ+ := ⟨a ^ 2, pow_pos ha 2⟩
  set h : ℍ → ℂ := fun τ ↦ 𝕢 (m : ℝ) τ ^ (a ^ 2) * f τ
  have hrel : ∀ τ : ℍ,
      h τ = (Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b))⁻¹ *
        (𝕢 1 (upperTriAct a b d ha hd τ) * j (upperTriAct a b d ha hd τ)) := fun τ ↦ by
    dsimp only [h, f]
    rw [qParam_one_upperTriAct hm ht τ]
    have hne : Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b) ≠ 0 :=
      pow_ne_zero _ (Complex.exp_ne_zero _)
    field_simp [hne]
    ring
  have hfper : Function.Periodic (f ∘ ofComplex) (m : ℝ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    dsimp only [f]
    have hshift : upperTriAct a b d ha hd ((m : ℝ) +ᵥ τ) =
        (ModularGroup.T ^ (a ^ 2 : ℤ)) • upperTriAct a b d ha hd τ := by
      ext
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, coe_upperTriAct,
        UpperHalfPlane.coe_vadd, coe_upperTriAct]
      have hadC : (a : ℂ) * (d : ℂ) = (m : ℂ) := by exact_mod_cast had
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp [hd0]
      push_cast
      linear_combination (a : ℂ) * hadC.symm
    rw [hshift, j_smul_SL2Z]
  have hhper : Function.Periodic (h ∘ ofComplex) (m : ℝ) := fun z ↦ by
    simpa [h] using congrArg₂ (fun x y ↦ x ^ (a ^ 2) * y)
      (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := (m : ℝ)) z) (hfper z)
  have hhmd : MDiff h :=
    ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
      mdifferentiable_coe).pow (a ^ 2)).mul (mdifferentiable_j_upperTriAct a b d ha hd)
  have hhbdd : IsBoundedAtImInfty h := by
    have htend : Tendsto (fun τ : ℍ ↦ upperTriAct a b d ha hd τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff]
      have hcomp : UpperHalfPlane.im ∘ (fun τ : ℍ ↦ upperTriAct a b d ha hd τ) =
          fun τ : ℍ ↦ ((a : ℝ) / d) * τ.im := by
        funext τ
        simp only [Function.comp_apply, im_upperTriAct]
        ring
      rw [hcomp]
      have hpos : (0 : ℝ) < (a : ℝ) / d := div_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
      exact Filter.Tendsto.const_mul_atTop hpos tendsto_comap
    have heq : h = fun τ ↦ (Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b))⁻¹ *
        (𝕢 1 (upperTriAct a b d ha hd τ) * j (upperTriAct a b d ha hd τ)) := funext hrel
    rw [heq]
    have hcbdd : IsBoundedAtImInfty
        (fun _ : ℍ ↦ (Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b))⁻¹) := by
      rw [isBoundedAtImInfty_iff]
      exact ⟨_, 0, fun _ _ ↦ le_rfl⟩
    exact hcbdd.mul (isBoundedAtImInfty_qParam_mul_j.comp_tendsto htend)
  have hhan : AnalyticAt ℂ (cuspFunction (m : ℝ) h) 0 :=
    analyticAt_cuspFunction_zero hmR hhper hhmd hhbdd
  refine ⟨meromorphicAt_of_analyticAt_qParam_pow_mul hmR (a ^ 2) hhan, ?_⟩
  -- Identify the `q`-expansion of `h` at period `m` via `qExpansion_coeff_unique`.
  set F : PowerSeries ℂ := qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)
  set c : ℕ → ℂ := fun r ↦
    if a ^ 2 ∣ r then
      (((ζu ^ (a * b)) ^ (((r / a ^ 2 : ℕ) : ℤ) - 1) : ℂˣ) : ℂ) * F.coeff (r / a ^ 2)
    else 0
  have hsum : ∀ τ : ℍ, HasSum (fun r ↦ c r • 𝕢 (m : ℝ) τ ^ r) (h τ) := by
    intro τ
    have h0 := (hasSum_qExpansion_qParam_mul_j (upperTriAct a b d ha hd τ)).mul_left
      (Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b))⁻¹
    rw [← hrel τ] at h0
    have hinj : Function.Injective (fun n : ℕ ↦ a ^ 2 * n) :=
      mul_right_injective₀ (pow_ne_zero 2 ha.ne')
    refine (hinj.hasSum_iff fun r hr ↦ ?_).mp ?_
    · have hnd : ¬ a ^ 2 ∣ r := by
        rintro ⟨n, rfl⟩
        exact hr ⟨n, rfl⟩
      simp [c, hnd]
    · refine h0.congr_fun fun n ↦ ?_
      have hdvd : a ^ 2 ∣ a ^ 2 * n := dvd_mul_right _ _
      have hdiv : a ^ 2 * n / a ^ 2 = n := Nat.mul_div_cancel_left n (pow_pos ha 2)
      have hq := qParam_one_upperTriAct hm ht τ
      change 𝕢 1 (upperTriAct a b d ha hd τ) =
          Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b) * 𝕢 (m : ℝ) τ ^ a ^ 2 at hq
      simp only [Function.comp_apply, c, hdvd, ↓reduceIte, hdiv, smul_eq_mul, hq, mul_pow,
        ← pow_mul]
      have hζpow : (((ζu ^ (a * b)) ^ ((n : ℤ) - 1) : ℂˣ) : ℂ) =
          (Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b))⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I / m) ^ (a * b)) ^ n := by
        rw [_root_.zpow_sub, zpow_one, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        simp only [ζu, Units.val_mk0]
        ring
      rw [hζpow]
      dsimp only [F]
      ring
  have hcoeff : ∀ r : ℕ, (qExpansion (m : ℝ) h).coeff r = c r :=
    fun r ↦ (UpperHalfPlane.qExpansion_coeff_unique hmR hhan hsum r).symm
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hmR hhan]
  ext n
  rw [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]
  simp only [twistExpand, one_mul, sub_neg_eq_add]
  by_cases hdvd : ((a ^ 2 : ℕ) : ℤ) ∣ n
  · obtain ⟨r, rfl⟩ := hdvd
    have h1 : ((k : ℕ) : ℤ) * r = ((a ^ 2 : ℕ) : ℤ) * r := rfl
    rw [← h1, LaurentSeries.coeff_expand_mul, coeff_twistLaurent]
    by_cases hr : r < -1
    · have hneg : ((k : ℕ) : ℤ) * r + (a ^ 2 : ℕ) < 0 := by
        have hkpos : (0 : ℤ) < (a ^ 2 : ℕ) := by exact_mod_cast pow_pos ha 2
        change ((a ^ 2 : ℕ) : ℤ) * r + (a ^ 2 : ℕ) < 0
        nlinarith
      simp only [hneg, ↓reduceIte]
      have hzero : (UpperHalfPlane.laurentQExpansion 1 j).coeff r = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (by rw [orderTop_laurentQExpansion_j]; exact WithTop.coe_lt_coe.mpr hr)
      rw [hzero, mul_zero]
    · push Not at hr
      have hnn : 0 ≤ ((k : ℕ) : ℤ) * r + (a ^ 2 : ℕ) := by
        have hkpos : (0 : ℤ) < (a ^ 2 : ℕ) := by exact_mod_cast pow_pos ha 2
        change 0 ≤ ((a ^ 2 : ℕ) : ℤ) * r + (a ^ 2 : ℕ)
        nlinarith
      simp only [not_lt.mpr hnn, ↓reduceIte]
      set idx : ℕ := (r + 1).toNat
      have hidx : (idx : ℤ) = r + 1 := Int.toNat_of_nonneg (by omega)
      have hnatAbs : (((k : ℕ) : ℤ) * r + (a ^ 2 : ℕ)).natAbs = a ^ 2 * idx := by
        have : ((k : ℕ) : ℤ) * r + (a ^ 2 : ℕ) = ((a ^ 2 * idx : ℕ) : ℤ) := by
          change ((a ^ 2 : ℕ) : ℤ) * r + (a ^ 2 : ℕ) = _
          push_cast
          rw [hidx]
          ring
        rw [this, Int.natAbs_natCast]
      rw [hnatAbs, hcoeff (a ^ 2 * idx)]
      have hdiv : a ^ 2 * idx / a ^ 2 = idx := Nat.mul_div_cancel_left idx (pow_pos ha 2)
      have hdvd_idx : a ^ 2 ∣ a ^ 2 * idx := dvd_mul_right (a ^ 2) idx
      simp only [c, hdvd_idx, ↓reduceIte, hdiv]
      rw [laurentQExpansion_j, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]
      simp only [one_mul, sub_neg_eq_add]
      have hr1 : ¬ r + 1 < 0 := by omega
      have hsub : (r + 1).natAbs = idx := by omega
      simp only [hr1, ↓reduceIte, hsub]
      have hexp : ((idx : ℤ) - 1) = r := by omega
      rw [hexp]
  · rw [LaurentSeries.coeff_expand_of_not_dvd k _ hdvd]
    split_ifs with hlt
    · rfl
    · rw [hcoeff]
      have hnd : ¬ a ^ 2 ∣ (n + (a ^ 2 : ℕ)).natAbs := by
        intro hdiv
        apply hdvd
        have hnn : 0 ≤ n + (a ^ 2 : ℕ) := not_lt.mp hlt
        have hcoe : ((n + (a ^ 2 : ℕ)).natAbs : ℤ) = n + (a ^ 2 : ℕ) := Int.natAbs_of_nonneg hnn
        have hdvdZ : ((a ^ 2 : ℕ) : ℤ) ∣ n + (a ^ 2 : ℕ) := by
          rw [← hcoe]
          exact Int.ofNat_dvd.mpr hdiv
        exact (dvd_add_left (dvd_refl _)).mp hdvdZ
      simp only [c, hnd, ↓reduceIte]

/-- Compatibility of `laurentQExpansion h` with polynomial coefficients of `∏ (X - f i τ)`. -/
theorem laurentQExpansion_prod_X_sub_C_coeff {ι : Type*} (s : Finset ι)
    {h : ℝ} (_hh : 0 < h) (f : ι → ℍ → ℂ)
    (hmer : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦
        (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) 0 ∧
      UpperHalfPlane.laurentQExpansion h (fun τ : ℍ ↦
        (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) =
      (∏ i ∈ s, ((Polynomial.X : (LaurentSeries ℂ)[X]) -
        Polynomial.C (UpperHalfPlane.laurentQExpansion h (f i)))).coeff k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    cases k with
    | zero =>
      simp only [(AddMonoidAlgebra.coeff_one_zero (M := ℕ))]
      refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_const 1, ?_⟩
      rw [show (fun _ : ℍ ↦ (1 : ℂ)) = (1 : ℍ → ℂ) from rfl,
        UpperHalfPlane.laurentQExpansion_one]
    | succ k' =>
      simp only [Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_const 0, ?_⟩
      rw [show (fun _ : ℍ ↦ (0 : ℂ)) = (0 : ℍ → ℂ) from rfl,
        UpperHalfPlane.laurentQExpansion_zero]
  | insert a s ha ih =>
    have hma := hmer a (Finset.mem_insert_self a s)
    have hms : ∀ i ∈ s, MeromorphicAt (cuspFunction h (f i)) 0 :=
      fun i hi ↦ hmer i (Finset.mem_insert_of_mem hi)
    have hfun : (fun τ : ℍ ↦
        (∏ i ∈ insert a s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) =
        (fun τ ↦ if k = 0 then 0 else
            (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff (k - 1)) -
        f a * (fun τ ↦ (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff k) := by
      funext τ
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      simp only [Pi.sub_apply, Pi.mul_apply]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    rw [hfun, Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    obtain ⟨hmk, hlk⟩ := ih hms k
    have hm1 : MeromorphicAt (cuspFunction h fun τ : ℍ ↦
        if k = 0 then 0 else
          (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff (k - 1)) 0 := by
      split_ifs
      · exact UpperHalfPlane.meromorphicAt_cuspFunction_const 0
      · exact (ih hms (k - 1)).1
    have hl1 : UpperHalfPlane.laurentQExpansion h (fun τ : ℍ ↦
        if k = 0 then 0 else
          (∏ i ∈ s, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i τ))).coeff (k - 1)) =
        (Polynomial.X * ∏ i ∈ s,
          ((Polynomial.X : (LaurentSeries ℂ)[X]) -
            Polynomial.C (UpperHalfPlane.laurentQExpansion h (f i)))).coeff k := by
      cases k with
      | zero =>
        simp only [↓reduceIte, Polynomial.coeff_X_mul_zero]
        exact UpperHalfPlane.laurentQExpansion_zero h
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Polynomial.coeff_X_mul]
        exact (ih hms k').2
    refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_sub hm1
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul hma hmk), ?_⟩
    rw [UpperHalfPlane.laurentQExpansion_sub hm1
        (UpperHalfPlane.meromorphicAt_cuspFunction_mul hma hmk),
      UpperHalfPlane.laurentQExpansion_mul hma hmk, hl1, hlk]

/-- Formal modular polynomial over `LaurentSeries R` given a unit `ζu : Rˣ` (playing the role of
an `m`-th root of unity). -/
noncomputable def formalModPoly {R : Type*} [CommRing R] (m : ℕ) (ζu : Rˣ) :
    (LaurentSeries R)[X] :=
  ∏ t ∈ (cosetReps m).attach,
    (Polynomial.X - Polynomial.C
      (twistExpand (ζu ^ (t.val.1 * t.val.2)) (pnatSq t.val.1 (cosetReps_pos_a t.property))
        (HahnSeries.mapRingHom (Int.castRingHom R) jLaurentZ)))

/-- Functoriality of `formalModPoly` under coefficient ring homomorphisms `φ : R →+* S`. -/
theorem map_formalModPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (ζu : Rˣ) :
    (formalModPoly m ζu).map (HahnSeries.mapRingHom φ) =
      formalModPoly m (Units.map φ.toMonoidHom ζu) := by
  simp only [formalModPoly]
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mapRingHom_twistExpand,
    ← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp]
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext fun _ ↦ by simp
  rw [hcomp, map_pow]

/-- Raising a primitive `m`-th root of unity to a power `r` coprime to `m` fixes `formalModPoly`. -/
private theorem formalModPoly_pow_eq {R : Type*} [CommRing R] {m : ℕ} (_hm : 0 < m)
    (ζu : Rˣ) (hζ : ζu ^ m = 1) {r : ℕ} (hr : Nat.Coprime r m) :
    formalModPoly m (ζu ^ r) = formalModPoly m ζu := by
  simp only [formalModPoly]
  -- For each `t = (a, b) ∈ cosetReps m`, `t ↦ (a, (r * b) % (m / a))` permutes `cosetReps m`.
  have hmap : ∀ t : {x // x ∈ cosetReps m},
      (t.val.1, r * t.val.2 % (m / t.val.1)) ∈ cosetReps m := by
    intro t
    obtain ⟨hdvd, hm0, hlt, hgcd⟩ := mem_cosetReps.mp t.property
    have hdpos : 0 < m / t.val.1 := cosetReps_pos_d t.property
    have hcop_d : Nat.Coprime r (m / t.val.1) := hr.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd)
    refine mem_cosetReps.mpr ⟨hdvd, hm0, Nat.mod_lt _ hdpos, ?_⟩
    have hmod_gcd : Nat.gcd (r * t.val.2 % (m / t.val.1)) (m / t.val.1) =
        Nat.gcd t.val.2 (m / t.val.1) := by
      rw [← Nat.gcd_rec (m / t.val.1) (r * t.val.2), Nat.gcd_comm,
        hcop_d.gcd_mul_left_cancel t.val.2]
    rw [Nat.gcd_assoc, hmod_gcd, ← Nat.gcd_assoc, hgcd]
  let f : {x // x ∈ cosetReps m} → {x // x ∈ cosetReps m} :=
    fun t ↦ ⟨(t.val.1, r * t.val.2 % (m / t.val.1)), hmap t⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have h1 : (f t₁).val.1 = (f t₂).val.1 := congrArg (fun x ↦ x.val.1) h
    have h2 : (f t₁).val.2 = (f t₂).val.2 := congrArg (fun x ↦ x.val.2) h
    dsimp only [f] at h1 h2
    rw [← h1] at h2
    have hdvd : t₁.val.1 ∣ m := (mem_cosetReps.mp t₁.property).1
    have hcop_d : Nat.Coprime r (m / t₁.val.1) := hr.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd)
    have hmodEq : t₁.val.2 ≡ t₂.val.2 [MOD m / t₁.val.1] :=
      Nat.ModEq.cancel_left_of_coprime hcop_d.symm h2
    have hb1 : t₁.val.2 < m / t₁.val.1 := (mem_cosetReps.mp t₁.property).2.2.1
    have hb2 : t₂.val.2 < m / t₁.val.1 := by rw [h1]; exact (mem_cosetReps.mp t₂.property).2.2.1
    have hb : t₁.val.2 = t₂.val.2 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmodEq
      exact hmodEq
    exact Subtype.ext (Prod.ext h1 hb)
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine Finset.prod_bij (fun t _ ↦ f t) (fun t _ ↦ Finset.mem_attach _ _)
    (fun t₁ _ t₂ _ h ↦ hf_inj h)
    (fun s _ ↦ let ⟨t, ht⟩ := hf_bij.2 s; ⟨t, Finset.mem_attach _ _, ht⟩)
    (fun t _ ↦ ?_)
  congr 2
  have hpow : (ζu ^ r) ^ (t.val.1 * t.val.2) = ζu ^ (t.val.1 * (r * t.val.2 % (m / t.val.1))) := by
    have had : t.val.1 * (m / t.val.1) = m := cosetReps_a_mul_d t.property
    have hdiv := Nat.div_add_mod (r * t.val.2) (m / t.val.1)
    have hmul : r * (t.val.1 * t.val.2) = m * (r * t.val.2 / (m / t.val.1)) +
        t.val.1 * (r * t.val.2 % (m / t.val.1)) := by
      calc r * (t.val.1 * t.val.2) = t.val.1 * (r * t.val.2) := by ring
        _ = t.val.1 * (m / t.val.1 * (r * t.val.2 / (m / t.val.1)) +
          r * t.val.2 % (m / t.val.1)) := by
            rw [hdiv]
        _ = (t.val.1 * (m / t.val.1)) * (r * t.val.2 / (m / t.val.1)) +
            t.val.1 * (r * t.val.2 % (m / t.val.1)) := by ring
        _ = m * (r * t.val.2 / (m / t.val.1)) + t.val.1 * (r * t.val.2 % (m / t.val.1)) := by
          rw [had]
    rw [← pow_mul, hmul, pow_add, pow_mul, hζ, one_pow, one_mul]
  change twistExpand ((ζu ^ r) ^ (t.val.1 * t.val.2)) (pnatSq t.val.1 _) _ =
    twistExpand (ζu ^ (t.val.1 * (r * t.val.2 % (m / t.val.1)))) (pnatSq t.val.1 _) _
  rw [hpow]

/-- Every coefficient of every Laurent coefficient of `formalModPoly m ζ` over `CyclotomicField m ℚ`
is a rational integer. -/
private theorem formalModPoly_coeff_mem_int_range {m : ℕ} (hm : 0 < m) (k : ℕ) (n : ℤ) :
    let ζu : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / m)) (Complex.exp_ne_zero _)
    ((formalModPoly m ζu).coeff k).coeff n ∈ (Int.castRingHom ℂ).range := by
  intro ζu
  have : NeZero m := ⟨hm.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  let ζK : CyclotomicField m ℚ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hζK : IsPrimitiveRoot ζK m := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  let ζKu : (CyclotomicField m ℚ)ˣ := Units.mk0 ζK (hζK.ne_zero hm.ne')
  have hζKu_pow : ζKu ^ m = 1 := Units.ext (by simpa [ζKu] using hζK.pow_eq_one)
  -- Embed `CyclotomicField m ℚ` into `ℂ` sending `ζK ↦ exp(2πi / m)`.
  have hζC : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) := Polynomial.cyclotomic.irreducible_rat hm
  have hminK : minpoly ℚ ζK = Polynomial.cyclotomic m ℚ :=
    (hζK.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hminC : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m)) (minpoly ℚ ζK) = 0 := by
    rw [hminK]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def] using hζC.isRoot_cyclotomic hm
  let ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ :=
    (hζK.powerBasis ℚ).lift (Complex.exp (2 * Real.pi * Complex.I / m)) hminC
  have hιζ : ι ζK = Complex.exp (2 * Real.pi * Complex.I / m) := by
    simpa [IsPrimitiveRoot.powerBasis_gen] using
      (hζK.powerBasis ℚ).lift_gen (Complex.exp (2 * Real.pi * Complex.I / m)) hminC
  have hιu : Units.map ι.toRingHom.toMonoidHom ζKu = ζu :=
    Units.ext (by simpa [ζKu, ζu] using hιζ)
  -- The coefficient `c ∈ CyclotomicField m ℚ` maps under `ι` to the complex coefficient.
  set c : CyclotomicField m ℚ := ((formalModPoly m ζKu).coeff k).coeff n
  have hιc : ι c = ((formalModPoly m ζu).coeff k).coeff n := by
    have hmap := map_formalModPoly ι.toRingHom m ζKu
    rw [hιu] at hmap
    have hcoeff := congrArg (fun P : (LaurentSeries ℂ)[X] ↦ (P.coeff k).coeff n) hmap
    simpa [c, Polynomial.coeff_map, HahnSeries.coeff_mapRingHom] using hcoeff
  -- Step 1: `c` is fixed by every `σ ∈ Gal(CyclotomicField m ℚ / ℚ)`, hence `c ∈ ℚ`.
  have hfixed : ∀ σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ, σ c = c := by
    intro σ
    set uσ : (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ) hirr σ
    set r : ℕ := (uσ : ZMod m).val
    have hr : Nat.Coprime r m := ZMod.val_coe_unit_coprime uσ
    have hσζ : σ ζK = ζK ^ r :=
      IsCyclotomicExtension.autEquivPow_spec (CyclotomicField m ℚ) hirr σ
    have hσu : Units.map σ.toRingHom.toMonoidHom ζKu = ζKu ^ r :=
      Units.ext (by simpa [ζKu] using hσζ)
    have hmap := map_formalModPoly σ.toRingHom m ζKu
    rw [hσu, formalModPoly_pow_eq hm ζKu hζKu_pow hr] at hmap
    have hcoeff := congrArg
      (fun P : (LaurentSeries (CyclotomicField m ℚ))[X] ↦ (P.coeff k).coeff n) hmap
    simpa [c, Polynomial.coeff_map, HahnSeries.coeff_mapRingHom] using hcoeff
  have hc_mem_bot : c ∈ (⊥ : IntermediateField ℚ (CyclotomicField m ℚ)) := by
    rw [← IsGalois.fixedField_top (F := ℚ) (E := CyclotomicField m ℚ),
      IntermediateField.mem_fixedField_iff]
    exact fun σ _ ↦ hfixed σ
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hc_mem_bot
  -- Step 2: `c` is integral over `ℤ` (since `ζK` is a root of `X^m - 1`, so all coefficients of
  -- `formalModPoly m ζKu` lie in `integralClosure ℤ (CyclotomicField m ℚ)`).
  have hζ_int : IsIntegral ℤ ζK := ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by
    simp [hζK.pow_eq_one]⟩
  have hA : c ∈ integralClosure ℤ (CyclotomicField m ℚ) := by
    let A := integralClosure ℤ (CyclotomicField m ℚ)
    let ζA : A := ⟨ζK, hζ_int⟩
    have hζA_pow : ζA ^ m = 1 := Subtype.ext (by simpa [ζA] using hζK.pow_eq_one)
    let ζAu : Aˣ := ⟨ζA, ζA ^ (m - 1),
      by rw [← pow_succ', Nat.sub_add_cancel hm, hζA_pow],
      by rw [← pow_succ, Nat.sub_add_cancel hm, hζA_pow]⟩
    have hsubu : Units.map A.val.toRingHom.toMonoidHom ζAu = ζKu := Units.ext rfl
    have hmap := map_formalModPoly A.val.toRingHom m ζAu
    rw [hsubu] at hmap
    have hcoeff := congrArg
      (fun P : (LaurentSeries (CyclotomicField m ℚ))[X] ↦ (P.coeff k).coeff n) hmap
    simp only [Polynomial.coeff_map, HahnSeries.coeff_mapRingHom] at hcoeff
    change ((formalModPoly m ζKu).coeff k).coeff n ∈ integralClosure ℤ (CyclotomicField m ℚ)
    rw [← hcoeff]
    exact (((formalModPoly m ζAu).coeff k).coeff n).property
  -- Step 3: `q ∈ ℚ` is integral over `ℤ`, hence `q ∈ ℤ`.
  have hq_int : IsIntegral ℤ q := by
    have : IsIntegral ℤ (algebraMap ℚ (CyclotomicField m ℚ) q) := hq.symm ▸ hA
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨z, ?_⟩
  rw [← hιc, ← hq, ← hz]
  simp

/-- Rational integrality of all Laurent `q`-expansion coefficients of `modPolyCoeff m k` for
`0 < m`. -/
theorem laurentQExpansion_modPolyCoeff_mem_int_range {m : ℕ} (hm : 0 < m) (k : ℕ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (modPolyCoeff m k)).coeff n ∈
      (algebraMap ℤ ℂ).range := by
  have h1per : Function.Periodic ((modPolyCoeff m k) ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← modular_T_smul]
      exact modPolyCoeff_smul_SL2Z hm k ModularGroup.T τ
  have hmer1 := meromorphicAt_cuspFunction_modPolyCoeff hm k
  set mPos : ℕ+ := ⟨m, hm⟩
  have hexp := UpperHalfPlane.laurentQExpansion_pnat_mul h1per hmer1 mPos
  simp only [mPos, PNat.mk_coe, mul_one] at hexp
  have hcoeff_eq : (UpperHalfPlane.laurentQExpansion 1 (modPolyCoeff m k)).coeff n =
      (UpperHalfPlane.laurentQExpansion (m : ℝ) (modPolyCoeff m k)).coeff ((m : ℤ) * n) := by
    rw [hexp]
    exact (LaurentSeries.coeff_expand_mul mPos
      (UpperHalfPlane.laurentQExpansion 1 (modPolyCoeff m k)) n).symm
  rw [hcoeff_eq]
  -- Match `laurentQExpansion m (modPolyCoeff m k)` with `(formalModPoly m ζu).coeff k`.
  set ζu : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / m)) (Complex.exp_ne_zero _)
  have hprod := laurentQExpansion_prod_X_sub_C_coeff (cosetReps m).attach
    (by exact_mod_cast hm : (0 : ℝ) < m)
    (fun t τ ↦ j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
      (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ))
    (fun t _ ↦ (meromorphicAt_and_laurentQExpansion_j_upperTriAct hm t.property).1) k
  have hL : UpperHalfPlane.laurentQExpansion (m : ℝ) (modPolyCoeff m k) =
      (formalModPoly m ζu).coeff k := by
    rw [show modPolyCoeff m k = fun τ ↦ (∏ t ∈ (cosetReps m).attach,
        ((Polynomial.X : ℂ[X]) - Polynomial.C (j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
          (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ)))).coeff k from rfl, hprod.2]
    have hpeq : ∏ i ∈ (cosetReps m).attach,
        ((Polynomial.X : (LaurentSeries ℂ)[X]) - Polynomial.C (UpperHalfPlane.laurentQExpansion
          (m : ℝ) fun τ ↦ j (upperTriAct i.val.1 i.val.2 (m / i.val.1)
            (cosetReps_pos_a i.property) (cosetReps_pos_d i.property) τ))) =
              formalModPoly m ζu := by
      simp only [formalModPoly]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [(meromorphicAt_and_laurentQExpansion_j_upperTriAct hm t.property).2, mapRingHom_jLaurentZ]
      rfl
    rw [hpeq]
  rw [hL]
  exact formalModPoly_coeff_mem_int_range hm k ((m : ℤ) * n)

/-- Unfolding identity for `modPolyAt`. -/
theorem modPolyAt_def (m : ℕ) (τ : ℍ) :
    modPolyAt m τ =
      ∏ t ∈ (cosetReps m).attach,
        (Polynomial.X - Polynomial.C (j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
          (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ))) := by
  rfl

/-- Unfolding identity for `modPolyCoeff`. -/
@[simp]
theorem modPolyCoeff_def (m : ℕ) (k : ℕ) (τ : ℍ) :
    modPolyCoeff m k τ = (modPolyAt m τ).coeff k := by
  rfl

/-- Degree upper bound `(modPolyAt m τ).natDegree ≤ (cosetReps m).card`. -/
theorem natDegree_modPolyAt_le (m : ℕ) (τ : ℍ) :
    (modPolyAt m τ).natDegree ≤ (cosetReps m).card := by
  rw [modPolyAt_def]
  calc (∏ t ∈ (cosetReps m).attach,
          ((Polynomial.X : ℂ[X]) - Polynomial.C (j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
            (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ)))).natDegree
      ≤ ∑ t ∈ (cosetReps m).attach,
          ((Polynomial.X : ℂ[X]) - Polynomial.C (j (upperTriAct t.val.1 t.val.2 (m / t.val.1)
            (cosetReps_pos_a t.property) (cosetReps_pos_d t.property) τ))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = (cosetReps m).card := by simp

/-- Unfolding identity for `twistExpand`. -/
@[simp]
theorem twistExpand_def {R : Type*} [CommRing R] (u : Rˣ) (k : ℕ+)
    (f : LaurentSeries R) :
    twistExpand u k f = LaurentSeries.expand R k (twistLaurent u f) := by
  rfl

/-- Unfolding identity for `formalModPoly`. -/
theorem formalModPoly_def {R : Type*} [CommRing R] (m : ℕ) (ζu : Rˣ) :
    formalModPoly m ζu =
      ∏ t ∈ (cosetReps m).attach,
        (Polynomial.X - Polynomial.C (twistExpand (ζu ^ (t.val.1 * t.val.2))
          (⟨t.val.1 ^ 2, pow_pos (cosetReps_pos_a t.property) 2⟩ : ℕ+)
          (HahnSeries.mapRingHom (Int.castRingHom R) jLaurentZ))) := by
  rfl

end TauCeti.ModularForm
