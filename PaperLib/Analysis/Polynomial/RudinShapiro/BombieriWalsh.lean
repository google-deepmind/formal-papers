module

public import PaperLib.Analysis.Polynomial.RudinShapiro.BihomogeneousRigidity
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Bombieri Bihomogeneous Hilbert Space and Walsh Substitution Unitarity

This module constructs the Bombieri-orthonormalized bihomogeneous Hilbert spaces and the
Hadamard–Walsh substitution operators governing dyadic Fourier moments of Rudin–Shapiro
polynomials under standard Lean axioms:

1. **Bombieri-orthonormalized bihomogeneous and transfer state spaces**: defines the dyadic
   frequency window `Polynomial.rsFreqRange a b = {-b, ..., a}`, the Bombieri Hilbert space
   `Polynomial.BihomogHilb a b`, the direct-sum state space `Polynomial.TransferHilb a b`, and
   the Bombieri scaling map `Polynomial.toBihomogCoeff` via `Polynomial.bombieriWeight`, proving
   exact Bombieri norm and inner-product identities (`Polynomial.norm_sq_bihomogHilb_eq_bombieri`,
   `Polynomial.inner_bihomogHilb_eq_bombieri`).
2. **Hadamard–Walsh substitution operators and Bombieri unitarity**: defines the Walsh polynomial
   coefficients `Polynomial.walshCoeff`, the homogeneous operator `Polynomial.walshHomogOp`, and
   its bihomogeneous tensor product `Polynomial.walshBihomogOp`, proving Bombieri unitarity
   (`Polynomial.inner_walshHomogOp`, `Polynomial.inner_walshBihomogOp`) and the polynomial
   substitution identity (`Polynomial.evalBihomog_toBihomogCoeff_walshBihomogOp`).

## Main declarations

- `Polynomial.rsFreqRange`, `Polynomial.rsFreqRange_def`, `Polynomial.mem_rsFreqRange`,
  `Polynomial.zero_mem_rsFreqRange`, `Polynomial.BihomogHilb`, `Polynomial.TransferHilb`.
- `Polynomial.bombieriWeight`, `Polynomial.bombieriWeight_def`, `Polynomial.bombieriWeight_pos`,
  `Polynomial.bombieriWeight_eq_mul`, `Polynomial.bombieriWeight_sq`, `Polynomial.toBihomogCoeff`,
  `Polynomial.toBihomogCoeff_def`, `Polynomial.toBihomogCoeff_apply`,
  `Polynomial.toBihomogCoeff_injective`, `Polynomial.norm_sq_bihomogHilb_eq_bombieri`,
  `Polynomial.inner_bihomogHilb_eq_bombieri`.
- `Polynomial.walshCoeff`, `Polynomial.walshCoeff_def`, `Polynomial.sum_walshCoeff_mul_pow`,
  `Polynomial.walshHomogOp`, `Polynomial.walshHomogOp_ofLp`, `Polynomial.inner_walshHomogOp`,
  `Polynomial.norm_walshHomogOp`, `Polynomial.walshBihomogOp`, `Polynomial.walshBihomogOp_ofLp`,
  `Polynomial.inner_walshBihomogOp`, `Polynomial.norm_walshBihomogOp`,
  `Polynomial.evalBihomog_toBihomogCoeff_walshBihomogOp`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real InnerProductSpace

namespace Polynomial

/-! ### Part 1: Bombieri-orthonormalized bihomogeneous space and state space -/

section BombieriSpace

/-- The dyadic frequency range `{-b, ..., a}` for bidegree `(a, b)`. -/
def rsFreqRange (a b : ℕ) : Finset ℤ := Finset.Icc (-(b : ℤ)) (a : ℤ)

/-- Unfolding equation for `Polynomial.rsFreqRange`. -/
theorem rsFreqRange_def (a b : ℕ) : rsFreqRange a b = Finset.Icc (-(b : ℤ)) (a : ℤ) := by rfl

@[simp, grind =]
theorem mem_rsFreqRange {a b : ℕ} {ℓ : ℤ} :
    ℓ ∈ rsFreqRange a b ↔ -(b : ℤ) ≤ ℓ ∧ ℓ ≤ (a : ℤ) := Finset.mem_Icc

/-- The zero frequency always belongs to `Polynomial.rsFreqRange a b`. -/
theorem zero_mem_rsFreqRange (a b : ℕ) : (0 : ℤ) ∈ rsFreqRange a b :=
  mem_rsFreqRange.mpr ⟨by omega, by omega⟩

/-- The Bombieri-orthonormalized Hilbert space of bihomogeneous forms of bidegree `(a, b)`. -/
abbrev BihomogHilb (a b : ℕ) : Type :=
  EuclideanSpace ℂ (Fin (a + 1) × Fin (b + 1))

/-- The frequency-indexed Hilbert space `W_{a, b} = ⨁_{ℓ = -b}^a B_{a, b}` in
Bombieri-orthonormalized coordinates. -/
abbrev TransferHilb (a b : ℕ) : Type :=
  EuclideanSpace ℂ ({ℓ : ℤ // ℓ ∈ rsFreqRange a b} × (Fin (a + 1) × Fin (b + 1)))

/-- The Bombieri scaling weight `√(C(a, i) * C(b, j))` attached to the `(i, j)` monomial of
bidegree `(a, b)`. -/
def bombieriWeight (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) : ℝ :=
  √((a.choose p.1.val * b.choose p.2.val : ℕ) : ℝ)

/-- Unfolding equation for `Polynomial.bombieriWeight`. -/
theorem bombieriWeight_def (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    bombieriWeight a b p = √((a.choose p.1.val * b.choose p.2.val : ℕ) : ℝ) := by rfl

/-- Every Bombieri weight in bidegree `(a, b)` is strictly positive. -/
theorem bombieriWeight_pos (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    0 < bombieriWeight a b p :=
  Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <| Nat.mul_pos
    (Nat.choose_pos (Nat.lt_succ_iff.mp p.1.isLt)) (Nat.choose_pos (Nat.lt_succ_iff.mp p.2.isLt))

/-- The Bombieri weight factors as the product of the two univariate binomial square roots. -/
theorem bombieriWeight_eq_mul (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    bombieriWeight a b p = √(a.choose p.1.val : ℝ) * √(b.choose p.2.val : ℝ) := by
  rw [bombieriWeight_def, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Squaring `Polynomial.bombieriWeight` recovers `C(a, i) * C(b, j)`. -/
theorem bombieriWeight_sq (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    bombieriWeight a b p ^ 2 = ((a.choose p.1.val * b.choose p.2.val : ℕ) : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

@[simp, grind =] theorem bombieriWeight_diag (a : ℕ) (i : Fin (a + 1)) :
    bombieriWeight a a (i, i) = (a.choose i.val : ℝ) := by
  rw [bombieriWeight_def, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]

@[simp, grind =] theorem bombieriWeight_zero (a b : ℕ) : bombieriWeight a b (0, 0) = 1 := by
  simp [bombieriWeight_def]

@[simp, grind =] theorem bombieriWeight_last (a b : ℕ) :
    bombieriWeight a b (Fin.last a, Fin.last b) = 1 := by
  simp [bombieriWeight_def]

/-- Converts a Bombieri-orthonormalized vector `x : BihomogHilb a b` into the polynomial
coefficient table `c_{i, j} = √(C(a, i) C(b, j)) * x_{i, j}` for `Polynomial.evalBihomog`. -/
def toBihomogCoeff (a b : ℕ) (x : BihomogHilb a b) : Fin (a + 1) × Fin (b + 1) → ℂ :=
  fun p ↦ (bombieriWeight a b p : ℂ) * x.ofLp p

/-- Unfolding equation for `Polynomial.toBihomogCoeff`. -/
theorem toBihomogCoeff_def (a b : ℕ) (x : BihomogHilb a b) :
    toBihomogCoeff a b x = fun p ↦ (bombieriWeight a b p : ℂ) * x.ofLp p := by rfl

@[simp, grind =] theorem toBihomogCoeff_apply (a b : ℕ) (x : BihomogHilb a b)
    (p : Fin (a + 1) × Fin (b + 1)) :
    toBihomogCoeff a b x p = (bombieriWeight a b p : ℂ) * x.ofLp p := by rfl

@[simp, grind =] theorem toBihomogCoeff_zero (a b : ℕ) : toBihomogCoeff a b 0 = 0 := by
  ext p; simp

@[simp, grind =] theorem toBihomogCoeff_add (a b : ℕ) (x y : BihomogHilb a b) :
    toBihomogCoeff a b (x + y) = toBihomogCoeff a b x + toBihomogCoeff a b y := by
  ext p; simp [mul_add]

@[simp, grind =] theorem toBihomogCoeff_sub (a b : ℕ) (x y : BihomogHilb a b) :
    toBihomogCoeff a b (x - y) = toBihomogCoeff a b x - toBihomogCoeff a b y := by
  ext p; simp [mul_sub]

@[simp, grind =] theorem toBihomogCoeff_smul (a b : ℕ) (c : ℂ) (x : BihomogHilb a b) :
    toBihomogCoeff a b (c • x) = c • toBihomogCoeff a b x := by
  ext p; simp only [toBihomogCoeff_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `Polynomial.toBihomogCoeff a b` commutes with finite sums. -/
theorem toBihomogCoeff_sum {ι : Type*} (a b : ℕ) (s : Finset ι) (f : ι → BihomogHilb a b) :
    toBihomogCoeff a b (∑ i ∈ s, f i) = ∑ i ∈ s, toBihomogCoeff a b (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, toBihomogCoeff_add, ih, Finset.sum_insert hi]

/-- `Polynomial.toBihomogCoeff a b` is injective. -/
theorem toBihomogCoeff_injective (a b : ℕ) : Function.Injective (toBihomogCoeff a b) := by
  intro x y hxy; ext p
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (bombieriWeight_pos a b p).ne') (congrFun hxy p)

@[simp, grind =]
theorem toBihomogCoeff_eq_zero_iff (a b : ℕ) (x : BihomogHilb a b) :
    toBihomogCoeff a b x = 0 ↔ x = 0 := by
  rw [← toBihomogCoeff_zero a b]; exact (toBihomogCoeff_injective a b).eq_iff

/-- The squared Hilbert norm on `Polynomial.BihomogHilb a b` equals the Bombieri norm squared
`∑_{i, j} |c_{i, j}|^2 / (C(a, i) C(b, j))`. -/
theorem norm_sq_bihomogHilb_eq_bombieri (a b : ℕ) (x : BihomogHilb a b) :
    ‖x‖ ^ 2 = ∑ p : Fin (a + 1) × Fin (b + 1),
      ‖toBihomogCoeff a b x p‖ ^ 2 / ((a.choose p.1.val * b.choose p.2.val : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hw := bombieriWeight_pos a b p
  have hden : ((a.choose p.1.val * b.choose p.2.val : ℕ) : ℝ) ≠ 0 := by
    rw [← bombieriWeight_sq]; exact pow_ne_zero 2 hw.ne'
  rw [toBihomogCoeff_apply, norm_mul, Complex.norm_of_nonneg hw.le, mul_pow,
    bombieriWeight_sq, mul_div_cancel_left₀ _ hden]

/-- The inner product on `Polynomial.BihomogHilb a b` equals the Bombieri inner product
`∑_{i, j} (C(a, i) C(b, j))⁻¹ conj(c_{i, j}) d_{i, j}`. -/
theorem inner_bihomogHilb_eq_bombieri (a b : ℕ) (x y : BihomogHilb a b) :
    ⟪x, y⟫_ℂ = ∑ p : Fin (a + 1) × Fin (b + 1),
      ((a.choose p.1.val * b.choose p.2.val : ℕ) : ℂ)⁻¹ *
        starRingEnd ℂ (toBihomogCoeff a b x p) * toBihomogCoeff a b y p := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hw : (bombieriWeight a b p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bombieriWeight_pos a b p).ne'
  have hsq : ((a.choose p.1.val * b.choose p.2.val : ℕ) : ℂ) =
      (bombieriWeight a b p : ℂ) * (bombieriWeight a b p : ℂ) := by
    rw [← sq]; exact_mod_cast (bombieriWeight_sq a b p).symm
  rw [toBihomogCoeff_apply, toBihomogCoeff_apply, map_mul, Complex.conj_ofReal, hsq,
    RCLike.inner_apply']
  field_simp [hw]

end BombieriSpace

/-! ### Part 2: Hadamard–Walsh substitution operator and unitarity -/

section WalshOperator

/-- Coefficient of `u^k v^{n - k}` in `((u + v) / √2)^i ((u - v) / √2)^{n - i}`. -/
def walshCoeff (n i k : ℕ) : ℂ :=
  ((X + 1 : ℂ[X]) ^ i * (X - 1 : ℂ[X]) ^ (n - i)).coeff k / (√2 : ℂ) ^ n

/-- Unfolding equation for `Polynomial.walshCoeff`. -/
theorem walshCoeff_def (n i k : ℕ) :
    walshCoeff n i k =
      ((X + 1 : ℂ[X]) ^ i * (X - 1 : ℂ[X]) ^ (n - i)).coeff k / (√2 : ℂ) ^ n := by rfl

private lemma sqrt_choose_ne (n : ℕ) (i : Fin (n + 1)) : (√(n.choose i.val : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)))).ne'

private lemma sqrt_choose_mul_self (n : ℕ) (i : Fin (n + 1)) :
    (√(n.choose i.val : ℝ) : ℂ) * (√(n.choose i.val : ℝ) : ℂ) = (n.choose i.val : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (n.choose i.val))

private lemma eq_zero_of_sum_pow_eq_zero {n : ℕ} {c : Fin (n + 1) → ℂ}
    (h : ∀ z : ℂ, ∑ i : Fin (n + 1), c i * z ^ i.val = 0) : c = 0 := by
  let p : ℂ[X] := ∑ i : Fin (n + 1), C (c i) * X ^ i.val
  have hp : p = 0 := Polynomial.funext fun z ↦ by simpa [p, eval_finsetSum] using h z
  ext i
  have hc : p.coeff i.val = 0 := by rw [hp, coeff_zero]
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.ext_iff.not.mp hj.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hc
  simpa using hc

private lemma sum_walshPoly_coeff_mul_pow {n i : ℕ} (hi : i ≤ n) (u v : ℂ) :
    ∑ k : Fin (n + 1),
        ((X + 1 : ℂ[X]) ^ i * (X - 1 : ℂ[X]) ^ (n - i)).coeff k.val * u ^ k.val * v ^ (n - k.val) =
      (u + v) ^ i * (u - v) ^ (n - i) := by
  let P : ℂ[X] := (X + 1 : ℂ[X]) ^ i * (X - 1 : ℂ[X]) ^ (n - i)
  have h1m : ((X + 1 : ℂ[X]) ^ i).Monic :=
    (by simpa [map_one] using monic_X_add_C (1 : ℂ) : (X + 1 : ℂ[X]).Monic).pow i
  have h2m : ((X - 1 : ℂ[X]) ^ (n - i)).Monic :=
    (by simpa [map_one] using monic_X_sub_C (1 : ℂ) : (X - 1 : ℂ[X]).Monic).pow (n - i)
  have h1d : ((X + 1 : ℂ[X]) ^ i).natDegree = i := by rw [← map_one C, natDegree_pow_X_add_C]
  have h2d : ((X - 1 : ℂ[X]) ^ (n - i)).natDegree = n - i := by
    rw [show (X - 1 : ℂ[X]) = X + C (-1) by simp [sub_eq_add_neg], natDegree_pow_X_add_C]
  have hPm : P.Monic := h1m.mul h2m
  have hPd : P.natDegree = n := by rw [h1m.natDegree_mul h2m, h1d, h2d, Nat.add_sub_of_le hi]
  by_cases hv : v = 0
  · subst hv
    rw [Finset.sum_eq_single (Fin.last n) (fun k _ hkn ↦ by
      have hlt : k.val < n :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hkn (Fin.ext h))
      rw [zero_pow (by omega : n - k.val ≠ 0), mul_zero])
      (fun hn ↦ (hn (Finset.mem_univ _)).elim)]
    have hcoeff : P.coeff n = 1 := by rw [← hPd]; exact hPm.coeff_natDegree
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_zero, sub_zero]
    rw [show ((X + 1 : ℂ[X]) ^ i * (X - 1 : ℂ[X]) ^ (n - i)).coeff n = 1 from hcoeff,
      one_mul, ← pow_add, Nat.add_sub_of_le hi]
  · have hmul : v ^ n * P.eval (u / v) =
        ∑ k : Fin (n + 1), P.coeff k.val * u ^ k.val * v ^ (n - k.val) := by
      rw [eval_eq_sum_range' (by omega : P.natDegree < n + 1), ← Fin.sum_univ_eq_sum_range,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show v ^ n = v ^ k.val * v ^ (n - k.val) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)], div_pow]
      field_simp [hv]
    rw [← hmul]; simp only [P, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one]
    rw [show v ^ n = v ^ i * v ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hi],
      show v ^ i * v ^ (n - i) * ((u / v + 1) ^ i * (u / v - 1) ^ (n - i)) =
        (v * (u / v + 1)) ^ i * (v * (u / v - 1)) ^ (n - i) by rw [mul_pow, mul_pow]; ring]
    congr 1 <;> [congr 1; congr 1] <;> field_simp [hv]

/-- Homogeneous Walsh expansion identity for `Polynomial.walshCoeff`. -/
theorem sum_walshCoeff_mul_pow {n i : ℕ} (hi : i ≤ n) (u v : ℂ) :
    ∑ k : Fin (n + 1), walshCoeff n i k.val * u ^ k.val * v ^ (n - k.val) =
      ((u + v) / (√2 : ℂ)) ^ i * ((u - v) / (√2 : ℂ)) ^ (n - i) := by
  have hsqrt : (√2 : ℂ) ^ n = (√2 : ℂ) ^ i * (√2 : ℂ) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  simp only [walshCoeff_def, div_mul_eq_mul_div, ← Finset.sum_div,
    sum_walshPoly_coeff_mul_pow hi u v, div_pow, hsqrt]
  ring

/-- The homogeneous degree-`n` Hadamard–Walsh substitution operator on
`EuclideanSpace ℂ (Fin (n + 1))` in Bombieri-orthonormalized coordinates. -/
def walshHomogOp (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 fun k ↦
    (√(n.choose k.val : ℝ) : ℂ)⁻¹ *
      ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * x.ofLp i * walshCoeff n i.val k.val
  map_add' x y := by
    ext k; simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext k
    change (√(n.choose k.val : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * (c * x.ofLp i) * walshCoeff n i.val k.val =
      c * ((√(n.choose k.val : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * x.ofLp i * walshCoeff n i.val k.val)
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Coordinate formula for `Polynomial.walshHomogOp`. -/
@[simp, grind =]
theorem walshHomogOp_ofLp (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) (k : Fin (n + 1)) :
    (walshHomogOp n x).ofLp k =
      (√(n.choose k.val : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * x.ofLp i * walshCoeff n i.val k.val :=
            by rfl

private lemma sum_walshHomogOp_mul_pow (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) (u v : ℂ) :
    ∑ k : Fin (n + 1), (√(n.choose k.val : ℝ) : ℂ) * (walshHomogOp n x).ofLp k *
        u ^ k.val * v ^ (n - k.val) =
      ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * x.ofLp i *
        ((u + v) / (√2 : ℂ)) ^ i.val * ((u - v) / (√2 : ℂ)) ^ (n - i.val) := by
  have h1 : ∀ k : Fin (n + 1),
      (√(n.choose k.val : ℝ) : ℂ) * (walshHomogOp n x).ofLp k * u ^ k.val * v ^ (n - k.val) =
        ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * x.ofLp i *
          (walshCoeff n i.val k.val * u ^ k.val * v ^ (n - k.val)) := fun k ↦ by
    rw [walshHomogOp_ofLp, ← mul_assoc, mul_inv_cancel₀ (sqrt_choose_ne n k), one_mul,
      Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_walshCoeff_mul_pow (Nat.lt_succ_iff.mp i.isLt) u v]; ring

private def walshGenVec (n : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ (√(n.choose i.val : ℝ) : ℂ) * z ^ i.val

private lemma walshHomogOp_walshGenVec_ofLp (n : ℕ) (z : ℂ) (k : Fin (n + 1)) :
    (walshHomogOp n (walshGenVec n z)).ofLp k =
      (√(n.choose k.val : ℝ) : ℂ) * ((z + 1) / (√2 : ℂ)) ^ k.val *
        ((z - 1) / (√2 : ℂ)) ^ (n - k.val) := by
  have hpoly : ∀ u : ℂ,
      ∑ j : Fin (n + 1),
        ((√(n.choose j.val : ℝ) : ℂ) * (walshHomogOp n (walshGenVec n z)).ofLp j -
          (n.choose j.val : ℂ) * ((z + 1) / (√2 : ℂ)) ^ j.val *
            ((z - 1) / (√2 : ℂ)) ^ (n - j.val)) * u ^ j.val = 0 := fun u ↦ by
    have hL := sum_walshHomogOp_mul_pow n (walshGenVec n z) u 1
    simp only [one_pow, mul_one] at hL
    have hA : ∑ i : Fin (n + 1), (√(n.choose i.val : ℝ) : ℂ) * (walshGenVec n z).ofLp i *
          ((u + 1) / (√2 : ℂ)) ^ i.val * ((u - 1) / (√2 : ℂ)) ^ (n - i.val) =
        (z * ((u + 1) / (√2 : ℂ)) + (u - 1) / (√2 : ℂ)) ^ n := by
      rw [add_pow, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [walshGenVec, WithLp.ofLp_toLp, mul_pow]
      linear_combination z ^ i.val * ((u +
          1) / (√2 : ℂ)) ^ i.val * ((u - 1) / (√2 : ℂ)) ^ (n - i.val) *
        sqrt_choose_mul_self n i
    have hR : (z * ((u + 1) / (√2 : ℂ)) + (u - 1) / (√2 : ℂ)) ^ n =
        ∑ j : Fin (n + 1), (n.choose j.val : ℂ) * ((z + 1) / (√2 : ℂ)) ^ j.val *
          ((z - 1) / (√2 : ℂ)) ^ (n - j.val) * u ^ j.val := by
      rw [show z * ((u + 1) / (√2 : ℂ)) + (u - 1) / (√2 : ℂ) =
          ((z + 1) / (√2 : ℂ)) * u + (z - 1) / (√2 : ℂ) by ring,
        add_pow, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    simp only [sub_mul, Finset.sum_sub_distrib, hL, hA, hR, sub_self]
  have hcoeff := sub_eq_zero.mp (congrFun (eq_zero_of_sum_pow_eq_zero hpoly) k)
  refine mul_left_cancel₀ (sqrt_choose_ne n k) ?_
  rw [hcoeff, ← mul_assoc, ← mul_assoc, sqrt_choose_mul_self]

private lemma inner_walshHomogOp_walshGenVec (n : ℕ) (z w : ℂ) :
    ⟪walshHomogOp n (walshGenVec n z), walshHomogOp n (walshGenVec n w)⟫_ℂ =
      ⟪walshGenVec n z, walshGenVec n w⟫_ℂ := by
  have hsq : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_ne : (√2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hL : ⟪walshHomogOp n (walshGenVec n z), walshHomogOp n (walshGenVec n w)⟫_ℂ =
      (((starRingEnd ℂ z + 1) / (√2 : ℂ)) * ((w + 1) / (√2 : ℂ)) +
        ((starRingEnd ℂ z - 1) / (√2 : ℂ)) * ((w - 1) / (√2 : ℂ))) ^ n := by
    rw [PiLp.inner_apply, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [walshHomogOp_walshGenVec_ofLp, RCLike.inner_apply', map_mul, map_pow, map_div₀,
      map_add, map_sub, map_one, Complex.conj_ofReal, mul_pow]
    linear_combination ((starRingEnd ℂ z + 1) / (√2 : ℂ)) ^ k.val * ((w + 1) / (√2 : ℂ)) ^ k.val *
      ((starRingEnd ℂ z - 1) / (√2 : ℂ)) ^ (n - k.val) * ((w - 1) / (√2 : ℂ)) ^ (n - k.val) *
      sqrt_choose_mul_self n k
  have hR : ⟪walshGenVec n z, walshGenVec n w⟫_ℂ = (starRingEnd ℂ z * w + 1) ^ n := by
    rw [PiLp.inner_apply, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [walshGenVec, WithLp.ofLp_toLp, RCLike.inner_apply', map_mul, map_pow,
      Complex.conj_ofReal, one_pow, mul_one, mul_pow]
    linear_combination (starRingEnd ℂ z) ^ i.val * w ^ i.val * sqrt_choose_mul_self n i
  rw [hL, hR]; congr 1
  calc ((starRingEnd ℂ z + 1) / (√2 : ℂ)) * ((w + 1) / (√2 : ℂ)) +
        ((starRingEnd ℂ z - 1) / (√2 : ℂ)) * ((w - 1) / (√2 : ℂ))
      = ((starRingEnd ℂ z + 1) * (w + 1) + (starRingEnd ℂ z - 1) * (w - 1)) /
          ((√2 : ℂ) * (√2 : ℂ)) := by field_simp [hsqrt_ne]
    _ = starRingEnd ℂ z * w + 1 := by rw [hsq]; ring

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) : x = ∑ i : ι, x.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  simp

/-- The homogeneous Walsh substitution operator `Polynomial.walshHomogOp n` is unitary. -/
theorem inner_walshHomogOp (n : ℕ) (x y : EuclideanSpace ℂ (Fin (n + 1))) :
    ⟪walshHomogOp n x, walshHomogOp n y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let e : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  have hbasis : ∀ i j : Fin (n + 1),
      ⟪walshHomogOp n (e i), walshHomogOp n (e j)⟫_ℂ = ⟪e i, e j⟫_ℂ := by
    have hzw : ∀ z w : ℂ,
        ∑ i : Fin (n + 1),
          (∑ j : Fin (n + 1),
            ((√(n.choose i.val : ℝ) : ℂ) * (√(n.choose j.val : ℝ) : ℂ) *
              (⟪walshHomogOp n (e i), walshHomogOp n (e j)⟫_ℂ - ⟪e i, e j⟫_ℂ)) * w ^ j.val) *
            z ^ i.val = 0 := fun z w ↦ by
      have hgen := sub_eq_zero.mpr (inner_walshHomogOp_walshGenVec n (starRingEnd ℂ z) w)
      have hv1 : walshGenVec n (starRingEnd ℂ z) =
          ∑ i : Fin (n + 1), ((√(n.choose i.val : ℝ) : ℂ) * (starRingEnd ℂ z) ^ i.val) • e i :=
        euclideanSpace_eq_sum_single _
      have hv2 : walshGenVec n w =
          ∑ j : Fin (n + 1), ((√(n.choose j.val : ℝ) : ℂ) * w ^ j.val) • e j :=
        euclideanSpace_eq_sum_single _
      rw [hv1, hv2, map_sum, map_sum] at hgen
      simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul, map_pow,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] at hgen
      rw [← hgen, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    intro i j
    have hi' : ∀ w : ℂ,
        ∑ j : Fin (n + 1),
          ((√(n.choose i.val : ℝ) : ℂ) * (√(n.choose j.val : ℝ) : ℂ) *
            (⟪walshHomogOp n (e i), walshHomogOp n (e j)⟫_ℂ - ⟪e i, e j⟫_ℂ)) * w ^ j.val = 0 :=
      fun w ↦ congrFun (eq_zero_of_sum_pow_eq_zero fun z ↦ hzw z w) i
    have hij := congrFun (eq_zero_of_sum_pow_eq_zero hi') j
    exact sub_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left
      (mul_ne_zero (sqrt_choose_ne n i) (sqrt_choose_ne n j)))
  rw [euclideanSpace_eq_sum_single x, euclideanSpace_eq_sum_single y, map_sum, map_sum]
  simp only [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hbasis i j]

/-- The homogeneous Walsh substitution operator `Polynomial.walshHomogOp n` preserves norms. -/
theorem norm_walshHomogOp (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖walshHomogOp n x‖ = ‖x‖ := by
  have hsq : ‖walshHomogOp n x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re (inner_walshHomogOp n x x)
  nlinarith [norm_nonneg (walshHomogOp n x), norm_nonneg x]

/-- The bihomogeneous Hadamard–Walsh substitution operator `U` on `Polynomial.BihomogHilb a b`,
inducing `(u, v; u', v') ↦ ((u + v)/√2, (u - v)/√2; (u' + v')/√2, (u' - v')/√2)`. -/
def walshBihomogOp (a b : ℕ) : BihomogHilb a b →ₗ[ℂ] BihomogHilb a b where
  toFun x := WithLp.toLp 2 fun p ↦
    (bombieriWeight a b p : ℂ)⁻¹ *
      ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
        (bombieriWeight a b (i, j) : ℂ) * x.ofLp (i, j) *
          walshCoeff a i.val p.1.val * walshCoeff b j.val p.2.val
  map_add' x y := by
    ext p; simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext p
    change (bombieriWeight a b p : ℂ)⁻¹ *
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          (bombieriWeight a b (i, j) : ℂ) * (c * x.ofLp (i, j)) *
            walshCoeff a i.val p.1.val * walshCoeff b j.val p.2.val =
      c * ((bombieriWeight a b p : ℂ)⁻¹ *
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          (bombieriWeight a b (i, j) : ℂ) * x.ofLp (i, j) *
            walshCoeff a i.val p.1.val * walshCoeff b j.val p.2.val)
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate formula for `Polynomial.walshBihomogOp`. -/
@[simp, grind =]
theorem walshBihomogOp_ofLp (a b : ℕ) (x : BihomogHilb a b) (p : Fin (a + 1) × Fin (b + 1)) :
    (walshBihomogOp a b x).ofLp p =
      (bombieriWeight a b p : ℂ)⁻¹ *
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          (bombieriWeight a b (i, j) : ℂ) * x.ofLp (i, j) *
            walshCoeff a i.val p.1.val * walshCoeff b j.val p.2.val := by rfl

/-- The bihomogeneous Walsh substitution operator `Polynomial.walshBihomogOp` is unitary with
respect to the Bombieri inner product. -/
theorem inner_walshBihomogOp (a b : ℕ) (x y : BihomogHilb a b) :
    ⟪walshBihomogOp a b x, walshBihomogOp a b y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let L : BihomogHilb a b → BihomogHilb a b := fun u ↦
    WithLp.toLp 2 fun p ↦ (walshHomogOp a (WithLp.toLp 2 fun i ↦ u.ofLp (i, p.2))).ofLp p.1
  let R : BihomogHilb a b → BihomogHilb a b := fun u ↦
    WithLp.toLp 2 fun p ↦ (walshHomogOp b (WithLp.toLp 2 fun j ↦ u.ofLp (p.1, j))).ofLp p.2
  have hcomp : ∀ u : BihomogHilb a b, walshBihomogOp a b u = R (L u) := fun u ↦ by
    ext ⟨k, l⟩
    simp only [walshBihomogOp_ofLp, R, L, walshHomogOp_ofLp, bombieriWeight_eq_mul,
      Complex.ofReal_mul, mul_inv]
    rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hR : ∀ u v : BihomogHilb a b, ⟪R u, R v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦ by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact inner_walshHomogOp b (WithLp.toLp 2 fun j ↦ u.ofLp (i, j))
      (WithLp.toLp 2 fun j ↦ v.ofLp (i, j))
  have hL : ∀ u v : BihomogHilb a b, ⟪L u, L v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦ by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact inner_walshHomogOp a (WithLp.toLp 2 fun i ↦ u.ofLp (i, j))
      (WithLp.toLp 2 fun i ↦ v.ofLp (i, j))
  rw [hcomp x, hcomp y, hR, hL]

/-- The bihomogeneous Walsh substitution operator `Polynomial.walshBihomogOp` preserves norms. -/
theorem norm_walshBihomogOp (a b : ℕ) (x : BihomogHilb a b) : ‖walshBihomogOp a b x‖ = ‖x‖ := by
  have hsq : ‖walshBihomogOp a b x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re (inner_walshBihomogOp a b x x)
  nlinarith [norm_nonneg (walshBihomogOp a b x), norm_nonneg x]

/-- Polynomial substitution law for `Polynomial.walshBihomogOp`: applying `U` substitutes
`((u + v)/√2, (u - v)/√2, (u' + v')/√2, (u' - v')/√2)` into `Polynomial.evalBihomog`. -/
theorem evalBihomog_toBihomogCoeff_walshBihomogOp (a b : ℕ) (x : BihomogHilb a b)
    (u v u' v' : ℂ) :
    evalBihomog a b (toBihomogCoeff a b (walshBihomogOp a b x)) u v u' v' =
      evalBihomog a b (toBihomogCoeff a b x)
        ((u + v) / (√2 : ℂ)) ((u - v) / (√2 : ℂ))
        ((u' + v') / (√2 : ℂ)) ((u' - v') / (√2 : ℂ)) := by
  let F : Fin (a + 1) → Fin (b + 1) → Fin (a + 1) → Fin (b + 1) → ℂ := fun k l i j ↦
    toBihomogCoeff a b x (i, j) *
      (walshCoeff a i.val k.val * u ^ k.val * v ^ (a - k.val)) *
      (walshCoeff b j.val l.val * u' ^ l.val * v' ^ (b - l.val))
  rw [evalBihomog_def, evalBihomog_def]
  have hterm : ∀ k l, toBihomogCoeff a b (walshBihomogOp a b x) (k, l) *
      u ^ k.val * v ^ (a - k.val) * u' ^ l.val * v' ^ (b - l.val) = ∑ i, ∑ j, F k l i j :=
          fun k l ↦ by
    rw [toBihomogCoeff_apply, walshBihomogOp_ofLp, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (bombieriWeight_pos a b (k, l)).ne'), one_mul]
    simp only [F, toBihomogCoeff_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  have hswap : (∑ k, ∑ l, ∑ i, ∑ j, F k l i j) = ∑ i, ∑ j, ∑ k, ∑ l, F k l i j := by
    calc (∑ k, ∑ l, ∑ i, ∑ j, F k l i j)
        = ∑ k, ∑ i, ∑ l, ∑ j, F k l i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, F k l i j := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ l, F k l i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, F k l i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : (∑ k, ∑ l, F k l i j) = toBihomogCoeff a b x (i, j) *
      ((∑ k : Fin (a + 1), walshCoeff a i.val k.val * u ^ k.val * v ^ (a - k.val)) *
       (∑ l : Fin (b + 1), walshCoeff b j.val l.val * u' ^ l.val * v' ^ (b - l.val))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by simp only [F]; ring
  rw [hfac, sum_walshCoeff_mul_pow (Nat.lt_succ_iff.mp i.isLt) u v,
    sum_walshCoeff_mul_pow (Nat.lt_succ_iff.mp j.isLt) u' v']; ring

end WalshOperator

end Polynomial
