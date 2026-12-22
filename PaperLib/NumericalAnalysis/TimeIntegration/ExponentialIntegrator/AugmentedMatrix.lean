module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Matrix.Normed

/-!
# Augmented Block Matrix Exponentials, ETD-$s$ Multistep Schemes, and Cox–Matthews ETDRK4

Practical exponential time integration for finite-dimensional semilinear ODEs
$u'(t) = L u(t) + N(t, u(t))$ built on the entire $\varphi$-series API (`PhiSeries`), backward
finite differences (`FiniteDifference`), and explicit fourth-order Runge–Kutta (`RungeKuttaFour`),
keeping `Matrix.Norms.Operator` strictly inside private proof scopes:

1. **Sidje / Al-Mohy–Higham Augmented Block Matrix Exponential**: algebraic block-power laws over
   arbitrary semirings, simultaneous $\varphi_c(A)$ extraction ($0 \le c \le p$) over complete
   normed $\mathbb{Q}$-algebras, scaled-time $\Delta t^c \varphi_c(\Delta t L)$ extraction, block
   vector action identities, and exact Duhamel polynomial-forcing bridge.
2. **ETD-$s$ (Exponential Adams–Bashforth) Multistep Integrators**: rising-factorial operator
   weights `etdABWeight` with Bochner integral representation, general $s$-step update
   `etdMultistepUpdate` specializing to `etd1Update` and `etd2Update`, and exactness on arbitrary
   polynomial-in-time forcing of degree $< s$.
3. **Cox–Matthews ETDRK4 Scheme**: invertibility-free weights `etdrk4Alpha`, `etdrk4Beta`,
   `etdrk4Gamma`, stiff order-$1$/$2$/$3$ identities for arbitrary matrices, exact $L = 0$ reduction
   to `rk4Step`, and exactness on constant and quadratic-in-time non-autonomous forcing.

## Main declarations

- `NumericalAnalysis.extractBlock`, `NumericalAnalysis.extractBlockVec`,
  `NumericalAnalysis.stackBlockVec`, `NumericalAnalysis.augmentedBlockMatrix`: block extraction,
  block-vector stacking, and the augmented block matrix.
- `NumericalAnalysis.extractBlock_augmentedBlockMatrix_pow_zero_zero`,
  `NumericalAnalysis.extractBlock_augmentedBlockMatrix_pow_zero_col`,
  `NumericalAnalysis.extractBlock_augmentedBlockMatrix_pow_zero_col_of_lt`,
  `NumericalAnalysis.extractBlock_augmentedBlockMatrix_pow_zero_col_of_le`,
  `NumericalAnalysis.extractBlock_augmentedBlockMatrix_pow_pos`: algebraic block-power laws.
- `NumericalAnalysis.extractBlock_exp_augmentedBlockMatrix_zero_zero`,
  `NumericalAnalysis.extractBlock_exp_augmentedBlockMatrix_zero_col`,
  `NumericalAnalysis.extractBlock_exp_augmentedBlockMatrix_pos`,
  `NumericalAnalysis.extractBlockVec_exp_augmentedBlockMatrix_zero`,
  `NumericalAnalysis.extractBlock_exp_augmentedBlockMatrix_three`,
  `NumericalAnalysis.extractBlock_exp_smul_augmentedBlockMatrix_zero_col`,
  `NumericalAnalysis.extractBlock_exp_smul_augmentedBlockMatrix_pos`,
  `NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_zero`,
  `NumericalAnalysis.extractBlockVec_exp_smul_augmentedBlockMatrix_eq_duhamel`: Sidje /
  Al-Mohy–Higham augmented exponential theorems and polynomial-forcing Duhamel bridge.
- `NumericalAnalysis.etdABWeight`, `NumericalAnalysis.etdABWeight_mulVec_eq_integral`,
  `NumericalAnalysis.etdMultistepUpdate`, `NumericalAnalysis.etd1Update`,
  `NumericalAnalysis.etd2Update`, `NumericalAnalysis.etdMultistepUpdate_zero_step`,
  `NumericalAnalysis.etdMultistepUpdate_const_forcing`,
  `NumericalAnalysis.etdMultistepUpdate_poly_forcing`,
  `NumericalAnalysis.etd2Update_affine_forcing`,
  `NumericalAnalysis.etdMultistepUpdate_three_quadratic_forcing`: ETD-$s$ hierarchy and exactness.
- `NumericalAnalysis.etdrk4Alpha`, `NumericalAnalysis.etdrk4Beta`,
  `NumericalAnalysis.etdrk4Gamma`, `NumericalAnalysis.etdrk4Alpha_add_two_beta_add_gamma`,
  `NumericalAnalysis.etdrk4Beta_add_gamma`, `NumericalAnalysis.etdrk4_stiff_order_three`,
  `NumericalAnalysis.etdrk4StageA`, `NumericalAnalysis.etdrk4StageB`,
  `NumericalAnalysis.etdrk4StageC`, `NumericalAnalysis.etdrk4Update`,
  `NumericalAnalysis.etdrk4Update_zero_step`, `NumericalAnalysis.etdrk4Update_zero_linear`,
  `NumericalAnalysis.etdrk4Update_const_forcing`,
  `NumericalAnalysis.etdrk4Update_quadratic_forcing`: Cox–Matthews ETDRK4 and exactness theorems.
- `NumericalAnalysis.exists_augmentedBlockMatrix_exp_ne_zero`,
  `NumericalAnalysis.etdABWeight_two_zero_ne_phiSeries_three_zero`,
  `NumericalAnalysis.exists_etdrk4Update_ne_rk4Step`: nontriviality and separation witnesses.

## References

* Nathanael Bosch, Philipp Hennig, Filip Tronarp, *Probabilistic Exponential Integrators*,
  arXiv:2305.14978 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory NormedSpace Polynomial
open scoped Matrix Topology

namespace NumericalAnalysis

/-! ### Block Extraction, Stacking, and the Augmented Block Matrix -/

section BlockMatrix

variable {p : ℕ} {ι R : Type*}

/-- Extracts the `(r, c)`-th `ι × ι` block of a block matrix indexed by `Fin (p + 1) × ι`. -/
def extractBlock (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R)
    (r c : Fin (p + 1)) : Matrix ι ι R :=
  Matrix.of fun i j ↦ M (r, i) (c, j)

/-- Definitional unfolding of `extractBlock`. -/
theorem extractBlock_def (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R)
    (r c : Fin (p + 1)) : extractBlock M r c = Matrix.of fun i j ↦ M (r, i) (c, j) := rfl

@[simp, grind =]
theorem extractBlock_apply (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R)
    (r c : Fin (p + 1)) (i j : ι) : extractBlock M r c i j = M (r, i) (c, j) := rfl

@[simp]
theorem extractBlock_zero [Zero R] (r c : Fin (p + 1)) :
    extractBlock (0 : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) r c = 0 := by ext i j; simp

@[simp]
theorem extractBlock_add [Add R]
    (M N : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (r c : Fin (p + 1)) :
    extractBlock (M + N) r c = extractBlock M r c + extractBlock N r c := by ext i j; simp

@[simp]
theorem extractBlock_neg [Neg R]
    (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (r c : Fin (p + 1)) :
    extractBlock (-M) r c = -extractBlock M r c := by ext i j; simp

@[simp]
theorem extractBlock_sub [Sub R]
    (M N : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (r c : Fin (p + 1)) :
    extractBlock (M - N) r c = extractBlock M r c - extractBlock N r c := by ext i j; simp

@[simp]
theorem extractBlock_smul {S : Type*} [SMul S R] (a : S)
    (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (r c : Fin (p + 1)) :
    extractBlock (a • M) r c = a • extractBlock M r c := by ext i j; simp

/-- Extracting a block from the identity block matrix yields `1` on the diagonal and `0`
elsewhere. -/
theorem extractBlock_one [DecidableEq ι] [Zero R] [One R] (r c : Fin (p + 1)) :
    extractBlock (1 : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) r c =
      if r = c then 1 else 0 := by
  ext i j
  by_cases hrc : r = c
  · subst hrc; simp [Matrix.one_apply]
  · simp [hrc]

/-- Block matrix multiplication identity for `extractBlock`. -/
theorem extractBlock_mul [Fintype ι] [NonUnitalNonAssocSemiring R]
    (M N : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (r c : Fin (p + 1)) :
    extractBlock (M * N) r c = ∑ m : Fin (p + 1), extractBlock M r m * extractBlock N m c := by
  ext i j
  simp only [extractBlock_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Extracts the `r`-th `ι`-indexed subvector of a block vector on `Fin (p + 1) × ι`. -/
def extractBlockVec (v : Fin (p + 1) × ι → R) (r : Fin (p + 1)) : ι → R := fun i ↦ v (r, i)

/-- Definitional unfolding of `extractBlockVec`. -/
theorem extractBlockVec_def (v : Fin (p + 1) × ι → R) (r : Fin (p + 1)) :
    extractBlockVec v r = fun i ↦ v (r, i) := rfl

@[simp, grind =]
theorem extractBlockVec_apply (v : Fin (p + 1) × ι → R) (r : Fin (p + 1)) (i : ι) :
    extractBlockVec v r i = v (r, i) := rfl

/-- Stacks a leading vector `u : ι → R` above `p` augmented blocks `w : Fin p → ι → R`. -/
def stackBlockVec (u : ι → R) (w : Fin p → ι → R) : Fin (p + 1) × ι → R :=
  fun x ↦ Fin.cases u w x.1 x.2

/-- Definitional unfolding of `stackBlockVec`. -/
theorem stackBlockVec_def (u : ι → R) (w : Fin p → ι → R) :
    stackBlockVec u w = fun x ↦ Fin.cases u w x.1 x.2 := rfl

@[simp, grind =]
theorem stackBlockVec_zero (u : ι → R) (w : Fin p → ι → R) (i : ι) :
    stackBlockVec u w (0, i) = u i := rfl

@[simp, grind =]
theorem stackBlockVec_succ (u : ι → R) (w : Fin p → ι → R) (j : Fin p) (i : ι) :
    stackBlockVec u w (j.succ, i) = w j i := rfl

@[simp, grind =]
theorem extractBlockVec_stackBlockVec_zero (u : ι → R) (w : Fin p → ι → R) :
    extractBlockVec (stackBlockVec u w) 0 = u := rfl

@[simp, grind =]
theorem extractBlockVec_stackBlockVec_succ (u : ι → R) (w : Fin p → ι → R) (j : Fin p) :
    extractBlockVec (stackBlockVec u w) j.succ = w j := rfl

/-- Block matrix-vector multiplication identity for `extractBlockVec`. -/
theorem extractBlockVec_mulVec [Fintype ι] [NonUnitalNonAssocSemiring R]
    (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (v : Fin (p + 1) × ι → R)
    (r : Fin (p + 1)) :
    extractBlockVec (M *ᵥ v) r =
      ∑ c : Fin (p + 1), extractBlock M r c *ᵥ extractBlockVec v c := by
  ext i
  simp only [extractBlockVec_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    extractBlock_apply, Fintype.sum_prod_type]

/-- The Sidje / Al-Mohy–Higham `(p + 1) × (p + 1)` augmented block matrix associated with
`A : Matrix ι ι R`: block `(0, 0)` equals `A`, superdiagonal blocks `(r, r + 1)` equal `1`,
and all remaining blocks vanish. -/
def augmentedBlockMatrix [DecidableEq ι] [Zero R] [One R] (A : Matrix ι ι R) :
    Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R :=
  Matrix.of fun x y ↦
    if x.1 = 0 ∧ y.1 = 0 then A x.2 y.2
    else if (x.1 : ℕ) + 1 = (y.1 : ℕ) then if x.2 = y.2 then 1 else 0
    else 0

/-- Definitional unfolding of `augmentedBlockMatrix`. -/
theorem augmentedBlockMatrix_def [DecidableEq ι] [Zero R] [One R] (A : Matrix ι ι R) :
    augmentedBlockMatrix (p := p) A =
      Matrix.of fun x y ↦
        if x.1 = 0 ∧ y.1 = 0 then A x.2 y.2
        else if (x.1 : ℕ) + 1 = (y.1 : ℕ) then if x.2 = y.2 then 1 else 0
        else 0 := rfl

@[simp, grind =]
theorem augmentedBlockMatrix_apply [DecidableEq ι] [Zero R] [One R] (A : Matrix ι ι R)
    (x y : Fin (p + 1) × ι) :
    augmentedBlockMatrix (p := p) A x y =
      if x.1 = 0 ∧ y.1 = 0 then A x.2 y.2
      else if (x.1 : ℕ) + 1 = (y.1 : ℕ) then if x.2 = y.2 then 1 else 0
      else 0 := rfl

/-- Complete block description of `augmentedBlockMatrix A`. -/
theorem extractBlock_augmentedBlockMatrix [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (r c : Fin (p + 1)) :
    extractBlock (augmentedBlockMatrix (p := p) A) r c =
      if r = 0 ∧ c = 0 then A else if (r : ℕ) + 1 = (c : ℕ) then 1 else 0 := by
  ext i j
  by_cases h0 : r = 0 ∧ c = 0
  · simp [h0]
  · by_cases h1 : (r : ℕ) + 1 = (c : ℕ) <;> simp [h0, h1, Matrix.one_apply]

@[simp, grind =]
theorem extractBlock_augmentedBlockMatrix_zero_zero [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) : extractBlock (augmentedBlockMatrix (p := p) A) 0 0 = A := by
  simp [extractBlock_augmentedBlockMatrix]

end BlockMatrix

/-! ### Algebraic Block-Power Formulas for the Augmented Matrix -/

section AugmentedPowers

variable {p : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Top block-row powers of `augmentedBlockMatrix A`: block `(0, c)` of
`(augmentedBlockMatrix A) ^ k` equals `A ^ (k - c)` when `c ≤ k` and `0` when `k < c`. -/
theorem extractBlock_augmentedBlockMatrix_pow_zero_col (A : Matrix ι ι R)
    (c : Fin (p + 1)) (k : ℕ) :
    extractBlock (augmentedBlockMatrix (p := p) A ^ k) 0 c =
      if (c : ℕ) ≤ k then A ^ (k - (c : ℕ)) else 0 := by
  induction k generalizing c with
  | zero =>
    rw [pow_zero, extractBlock_one]
    by_cases hc : c = 0
    · subst hc; simp
    · have hpos : ¬ (c : ℕ) ≤ 0 := by have := Fin.val_ne_zero_iff.mpr hc; omega
      simp [Ne.symm hc, hpos]
  | succ k ih =>
    rw [pow_succ, extractBlock_mul]
    by_cases hc : c = 0
    · subst hc
      rw [Finset.sum_eq_single 0]
      · simp [ih 0, pow_succ]
      · intro m _ hm; rw [extractBlock_augmentedBlockMatrix]; simp [hm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · have hcpos : 0 < (c : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hc)
      let m₀ : Fin (p + 1) := ⟨(c : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single m₀]
      · rw [extractBlock_augmentedBlockMatrix, ite_eq_right (fun h ↦ hc h.2),
          ite_eq_left (show (m₀ : ℕ) + 1 = (c : ℕ) by dsimp [m₀]; omega), mul_one, ih m₀]
        by_cases hck : (c : ℕ) ≤ k + 1
        · rw [ite_eq_left (show (m₀ : ℕ) ≤ k by dsimp [m₀]; omega), ite_eq_left hck,
            show k - (m₀ : ℕ) = k + 1 - (c : ℕ) by dsimp [m₀]; omega]
        · rw [ite_eq_right (show ¬ (m₀ : ℕ) ≤ k by dsimp [m₀]; omega), ite_eq_right hck]
      · intro m _ hm
        rw [extractBlock_augmentedBlockMatrix]
        have h1 : ¬ (m : ℕ) + 1 = (c : ℕ) := fun heq ↦ hm (Fin.ext (by dsimp [m₀]; omega))
        simp [hc, h1]
      · intro hm₀; exact (hm₀ (Finset.mem_univ _)).elim

/-- Top-left block of `(augmentedBlockMatrix A) ^ k` equals `A ^ k`. -/
@[simp, grind =]
theorem extractBlock_augmentedBlockMatrix_pow_zero_zero (A : Matrix ι ι R) (k : ℕ) :
    extractBlock (augmentedBlockMatrix (p := p) A ^ k) 0 0 = A ^ k := by
  simp [extractBlock_augmentedBlockMatrix_pow_zero_col]

/-- Top block-row of `(augmentedBlockMatrix A) ^ k` vanishes strictly below the column index. -/
theorem extractBlock_augmentedBlockMatrix_pow_zero_col_of_lt (A : Matrix ι ι R)
    {c : Fin (p + 1)} {k : ℕ} (hk : k < (c : ℕ)) :
    extractBlock (augmentedBlockMatrix (p := p) A ^ k) 0 c = 0 := by
  rw [extractBlock_augmentedBlockMatrix_pow_zero_col, ite_eq_right (not_le.mpr hk)]

/-- Top block-row of `(augmentedBlockMatrix A) ^ k` equals `A ^ (k - c)` whenever `c ≤ k`. -/
theorem extractBlock_augmentedBlockMatrix_pow_zero_col_of_le (A : Matrix ι ι R)
    {c : Fin (p + 1)} {k : ℕ} (hk : (c : ℕ) ≤ k) :
    extractBlock (augmentedBlockMatrix (p := p) A ^ k) 0 c = A ^ (k - (c : ℕ)) := by
  rw [extractBlock_augmentedBlockMatrix_pow_zero_col, ite_eq_left hk]

/-- Lower block rows (`r > 0`) of `(augmentedBlockMatrix A) ^ k` form the strict upper-triangular
nilpotent shift: block `(r, c)` equals `1` if `r + k = c` and `0` otherwise. -/
theorem extractBlock_augmentedBlockMatrix_pow_pos (A : Matrix ι ι R)
    {r : Fin (p + 1)} (hr : 0 < (r : ℕ)) (c : Fin (p + 1)) (k : ℕ) :
    extractBlock (augmentedBlockMatrix (p := p) A ^ k) r c =
      if (r : ℕ) + k = (c : ℕ) then 1 else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, extractBlock_one, add_zero]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Fin.val_inj.ne.mpr hrc]
  | succ k ih =>
    rw [pow_succ', extractBlock_mul]
    have hr0 : r ≠ 0 := Fin.val_ne_zero_iff.mp (Nat.ne_of_gt hr)
    by_cases hlt : (r : ℕ) + 1 < p + 1
    · let m₀ : Fin (p + 1) := ⟨(r : ℕ) + 1, hlt⟩
      rw [Finset.sum_eq_single m₀]
      · rw [extractBlock_augmentedBlockMatrix, ite_eq_right (fun h ↦ hr0 h.1),
          ite_eq_left (rfl : (r : ℕ) + 1 = (m₀ : ℕ)), one_mul, ih (by dsimp [m₀]; omega)]
        simp [m₀, add_assoc, add_comm 1 k]
      · intro m _ hm
        rw [extractBlock_augmentedBlockMatrix]
        have h1 : ¬ (r : ℕ) + 1 = (m : ℕ) := fun heq ↦ hm (Fin.ext heq.symm)
        simp [hr0, h1]
      · intro hm₀; exact (hm₀ (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun m _ ↦ by
          rw [extractBlock_augmentedBlockMatrix]
          have h1 : ¬ (r : ℕ) + 1 = (m : ℕ) := by omega
          simp [hr0, h1],
        ite_eq_right (by omega)]

end AugmentedPowers

/-! ### Sidje / Al-Mohy–Higham Augmented Matrix Exponential Theorems -/

section AugmentedExpRat

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

private theorem hasSum_extractBlock_exp (p : ℕ)
    (M : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R) (r c : Fin (p + 1)) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • extractBlock (M ^ k) r c)
      (extractBlock (NormedSpace.exp M) r c) := by
  let e : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) R →+ Matrix ι ι R :=
    { toFun := fun B ↦ extractBlock B r c
      map_zero' := extractBlock_zero r c
      map_add' := fun B₁ B₂ ↦ extractBlock_add B₁ B₂ r c }
  have he : Continuous e := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_id.matrix_elem (r, i) (c, j)
  have h0 := hasSum_matrix_phiSeries 0 M
  rw [matrix_phiSeries_zero] at h0
  simpa only [Function.comp_def, e, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_zero,
    extractBlock_smul] using h0.map e he

/-- **Sidje / Al-Mohy–Higham Augmented Exponential Theorem** (top block row): over any complete
normed `ℚ`-algebra `R`, block `(0, c)` of `exp (augmentedBlockMatrix A)` equals `phiSeries c A`
for every `c : Fin (p + 1)`. -/
theorem extractBlock_exp_augmentedBlockMatrix_zero_col (p : ℕ) (A : Matrix ι ι R)
    (c : Fin (p + 1)) :
    extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := p) A)) 0 c =
      phiSeries (c : ℕ) A := by
  have h1 := hasSum_extractBlock_exp p (augmentedBlockMatrix (p := p) A) 0 c
  have hprefix : ∑ i ∈ Finset.range (c : ℕ),
      ((i.factorial : ℚ)⁻¹) • extractBlock (augmentedBlockMatrix (p := p) A ^ i) 0 c = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [extractBlock_augmentedBlockMatrix_pow_zero_col_of_lt A (Finset.mem_range.mp hi),
        smul_zero]
  rw [← add_zero (extractBlock _ 0 c), ← hprefix] at h1
  have hshift := (hasSum_nat_add_iff (c : ℕ)).mpr h1
  have hcongr : (fun n : ℕ ↦ (((n + (c : ℕ)).factorial : ℚ)⁻¹) •
        extractBlock (augmentedBlockMatrix (p := p) A ^ (n + (c : ℕ))) 0 c) =
      fun n : ℕ ↦ (((n + (c : ℕ)).factorial : ℚ)⁻¹) • A ^ n := by
    funext n
    rw [extractBlock_augmentedBlockMatrix_pow_zero_col_of_le A (Nat.le_add_left _ _),
      Nat.add_sub_cancel]
  rw [hcongr] at hshift
  exact hshift.unique (hasSum_matrix_phiSeries (c : ℕ) A)

/-- Top-left block of `exp (augmentedBlockMatrix A)` equals `exp A`. -/
@[simp, grind =]
theorem extractBlock_exp_augmentedBlockMatrix_zero_zero (p : ℕ) (A : Matrix ι ι R) :
    extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := p) A)) 0 0 = NormedSpace.exp A := by
  simpa [matrix_phiSeries_zero] using extractBlock_exp_augmentedBlockMatrix_zero_col p A 0

/-- Lower block rows (`r > 0`) of `exp (augmentedBlockMatrix A)`: block `(r, c)` equals
`((c - r)! : ℚ)⁻¹ • 1` when `r ≤ c` and `0` otherwise. -/
theorem extractBlock_exp_augmentedBlockMatrix_pos (p : ℕ) (A : Matrix ι ι R)
    {r : Fin (p + 1)} (hr : 0 < (r : ℕ)) (c : Fin (p + 1)) :
    extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := p) A)) r c =
      if (r : ℕ) ≤ (c : ℕ) then ((((c : ℕ) - (r : ℕ)).factorial : ℚ)⁻¹) • (1 : Matrix ι ι R)
      else 0 := by
  have h1 := hasSum_extractBlock_exp p (augmentedBlockMatrix (p := p) A) r c
  by_cases hrc : (r : ℕ) ≤ (c : ℕ)
  · rw [ite_eq_left hrc]
    have hsingle : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • extractBlock (augmentedBlockMatrix (p := p) A ^ k) r c)
        (((((c : ℕ) - (r : ℕ)).factorial : ℚ)⁻¹) • (1 : Matrix ι ι R)) := by
      convert hasSum_single ((c : ℕ) - (r : ℕ)) fun k hk ↦ ?_ using 1
      · rw [extractBlock_augmentedBlockMatrix_pow_pos A hr c, ite_eq_left (by omega)]
      · rw [extractBlock_augmentedBlockMatrix_pow_pos A hr c, ite_eq_right (by omega), smul_zero]
    exact h1.unique hsingle
  · rw [ite_eq_right hrc]
    have hzero : (fun k : ℕ ↦
        ((k.factorial : ℚ)⁻¹) • extractBlock (augmentedBlockMatrix (p := p) A ^ k) r c) = 0 := by
      funext k
      rw [Pi.zero_apply, extractBlock_augmentedBlockMatrix_pow_pos A hr c, ite_eq_right (by omega),
        smul_zero]
    rw [hzero] at h1
    exact h1.unique hasSum_zero

/-- **Block Vector Action Identity**: multiplying `stackBlockVec u w` by
`exp (augmentedBlockMatrix A)` yields `exp A *ᵥ u + ∑ j, phiSeries (j + 1) A *ᵥ w j` in block
`0`. -/
theorem extractBlockVec_exp_augmentedBlockMatrix_zero (p : ℕ) (A : Matrix ι ι R)
    (u : ι → R) (w : Fin p → ι → R) :
    extractBlockVec (NormedSpace.exp (augmentedBlockMatrix (p := p) A) *ᵥ stackBlockVec u w) 0 =
      NormedSpace.exp A *ᵥ u + ∑ j : Fin p, phiSeries ((j : ℕ) + 1) A *ᵥ w j := by
  rw [extractBlockVec_mulVec, Fin.sum_univ_succ, extractBlock_exp_augmentedBlockMatrix_zero_zero,
    extractBlockVec_stackBlockVec_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [extractBlock_exp_augmentedBlockMatrix_zero_col, extractBlockVec_stackBlockVec_succ,
    Fin.val_succ]

/-- The `4 × 4` (`p = 3`) augmented block exponential simultaneously harvests `exp A`,
`phiSeries 1 A`, `phiSeries 2 A`, and `phiSeries 3 A` in its top block row. -/
theorem extractBlock_exp_augmentedBlockMatrix_three (A : Matrix ι ι R) :
    extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := 3) A)) 0 0 = NormedSpace.exp A ∧
      extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := 3) A)) 0 1 = phiSeries 1 A ∧
      extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := 3) A)) 0 2 = phiSeries 2 A ∧
      extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := 3) A)) 0 3 = phiSeries 3 A :=
  ⟨extractBlock_exp_augmentedBlockMatrix_zero_zero 3 A,
    extractBlock_exp_augmentedBlockMatrix_zero_col 3 A 1,
    extractBlock_exp_augmentedBlockMatrix_zero_col 3 A 2,
    extractBlock_exp_augmentedBlockMatrix_zero_col 3 A 3⟩

end AugmentedExpRat

section AugmentedExpComm

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  [NormedCommRing 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]

/-- **Scaled Sidje / Al-Mohy–Higham Augmented Exponential Theorem** (top block row): block
`(0, c)` of `exp (dt • augmentedBlockMatrix L)` equals `dt ^ c • phiSeries c (dt • L)`. -/
theorem extractBlock_exp_smul_augmentedBlockMatrix_zero_col (p : ℕ) (dt : 𝕜) (L : Matrix ι ι 𝕜)
    (c : Fin (p + 1)) :
    extractBlock (NormedSpace.exp (dt • augmentedBlockMatrix (p := p) L)) 0 c =
      (dt ^ (c : ℕ)) • phiSeries (c : ℕ) (dt • L) := by
  have h1 := hasSum_extractBlock_exp p (dt • augmentedBlockMatrix (p := p) L) 0 c
  have hprefix : ∑ i ∈ Finset.range (c : ℕ), ((i.factorial : ℚ)⁻¹) •
      extractBlock ((dt • augmentedBlockMatrix (p := p) L) ^ i) 0 c = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [smul_pow, extractBlock_smul,
        extractBlock_augmentedBlockMatrix_pow_zero_col_of_lt L (Finset.mem_range.mp hi),
        smul_zero, smul_zero]
  rw [← add_zero (extractBlock _ 0 c), ← hprefix] at h1
  have hshift := (hasSum_nat_add_iff (c : ℕ)).mpr h1
  have hcongr : (fun n : ℕ ↦ (((n + (c : ℕ)).factorial : ℚ)⁻¹) •
        extractBlock ((dt • augmentedBlockMatrix (p := p) L) ^ (n + (c : ℕ))) 0 c) =
      fun n : ℕ ↦ (dt ^ (c : ℕ)) • ((((n + (c : ℕ)).factorial : ℚ)⁻¹) • (dt • L) ^ n) := by
    funext n
    rw [smul_pow, extractBlock_smul,
      extractBlock_augmentedBlockMatrix_pow_zero_col_of_le L (Nat.le_add_left _ _),
      Nat.add_sub_cancel, smul_pow, pow_add, mul_comm (dt ^ n) (dt ^ (c : ℕ)), mul_smul, smul_comm]
  rw [hcongr] at hshift
  exact hshift.unique ((hasSum_matrix_phiSeries (c : ℕ) (dt • L)).const_smul (dt ^ (c : ℕ)))

/-- Lower block rows (`r > 0`) of `exp (dt • augmentedBlockMatrix L)`: block `(r, c)` equals
`((c - r)! : ℚ)⁻¹ • (dt ^ (c - r) • 1)` when `r ≤ c` and `0` otherwise. -/
theorem extractBlock_exp_smul_augmentedBlockMatrix_pos (p : ℕ) (dt : 𝕜) (L : Matrix ι ι 𝕜)
    {r : Fin (p + 1)} (hr : 0 < (r : ℕ)) (c : Fin (p + 1)) :
    extractBlock (NormedSpace.exp (dt • augmentedBlockMatrix (p := p) L)) r c =
      if (r : ℕ) ≤ (c : ℕ) then
        ((((c : ℕ) - (r : ℕ)).factorial : ℚ)⁻¹) • (dt ^ ((c : ℕ) - (r : ℕ)) • (1 : Matrix ι ι 𝕜))
      else 0 := by
  have h1 := hasSum_extractBlock_exp p (dt • augmentedBlockMatrix (p := p) L) r c
  by_cases hrc : (r : ℕ) ≤ (c : ℕ)
  · rw [ite_eq_left hrc]
    have hsingle : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) •
          extractBlock ((dt • augmentedBlockMatrix (p := p) L) ^ k) r c)
        (((((c : ℕ) - (r : ℕ)).factorial : ℚ)⁻¹) •
          (dt ^ ((c : ℕ) - (r : ℕ)) • (1 : Matrix ι ι 𝕜))) := by
      convert hasSum_single ((c : ℕ) - (r : ℕ)) fun k hk ↦ ?_ using 1
      · rw [smul_pow, extractBlock_smul, extractBlock_augmentedBlockMatrix_pow_pos L hr c,
          ite_eq_left (by omega)]
      · rw [smul_pow, extractBlock_smul, extractBlock_augmentedBlockMatrix_pow_pos L hr c,
          ite_eq_right (by omega), smul_zero, smul_zero]
    exact h1.unique hsingle
  · rw [ite_eq_right hrc]
    have hzero : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) •
        extractBlock ((dt • augmentedBlockMatrix (p := p) L) ^ k) r c) = 0 := by
      funext k
      rw [Pi.zero_apply, smul_pow, extractBlock_smul,
        extractBlock_augmentedBlockMatrix_pow_pos L hr c, ite_eq_right (by omega),
        smul_zero, smul_zero]
    rw [hzero] at h1
    exact h1.unique hasSum_zero

/-- **Scaled Block Vector Action Identity**: multiplying `stackBlockVec u w` by
`exp (dt • augmentedBlockMatrix L)` yields
`exp (dt • L) *ᵥ u + ∑ j, dt ^ (j + 1) • (phiSeries (j + 1) (dt • L) *ᵥ w j)` in block `0`. -/
theorem extractBlockVec_exp_smul_augmentedBlockMatrix_zero (p : ℕ) (dt : 𝕜) (L : Matrix ι ι 𝕜)
    (u : ι → 𝕜) (w : Fin p → ι → 𝕜) :
    extractBlockVec
        (NormedSpace.exp (dt • augmentedBlockMatrix (p := p) L) *ᵥ stackBlockVec u w) 0 =
      NormedSpace.exp (dt • L) *ᵥ u +
        ∑ j : Fin p, (dt ^ ((j : ℕ) + 1)) • (phiSeries ((j : ℕ) + 1) (dt • L) *ᵥ w j) := by
  rw [extractBlockVec_mulVec, Fin.sum_univ_succ,
    extractBlock_exp_smul_augmentedBlockMatrix_zero_col, extractBlockVec_stackBlockVec_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, matrix_phiSeries_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [extractBlock_exp_smul_augmentedBlockMatrix_zero_col, extractBlockVec_stackBlockVec_succ,
    Fin.val_succ, Matrix.smul_mulVec]

end AugmentedExpComm

section AugmentedExpField

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]

/-- Field-scalar form of `extractBlock_exp_augmentedBlockMatrix_pos`: for `0 < r`, block `(r, c)`
of `exp (augmentedBlockMatrix A)` equals `((c - r)! : 𝕜)⁻¹ • 1` when `r ≤ c` and `0` otherwise. -/
theorem extractBlock_exp_augmentedBlockMatrix_pos_field (p : ℕ) (A : Matrix ι ι 𝕜)
    {r : Fin (p + 1)} (hr : 0 < (r : ℕ)) (c : Fin (p + 1)) :
    extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := p) A)) r c =
      if (r : ℕ) ≤ (c : ℕ) then ((((c : ℕ) - (r : ℕ)).factorial : 𝕜)⁻¹) • (1 : Matrix ι ι 𝕜)
      else 0 := by
  rw [extractBlock_exp_augmentedBlockMatrix_pos p A hr c]
  split_ifs
  · exact (inv_natCast_smul_eq 𝕜 ℚ _ (1 : Matrix ι ι 𝕜)).symm
  · rfl

end AugmentedExpField

section AugmentedDuhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Polynomial-Forcing Duhamel Bridge**: the top block of
`exp (dt • augmentedBlockMatrix L) *ᵥ stackBlockVec u c` equals the exact Duhamel solution to
$u'(t) = L u(t) + \sum_{j=0}^{p-1} \frac{t^j}{j!} c_j$ at time `dt`. -/
theorem extractBlockVec_exp_smul_augmentedBlockMatrix_eq_duhamel (p : ℕ) (L : Matrix ι ι ℝ)
    (dt : ℝ) (u : ι → ℝ) (c : Fin p → ι → ℝ) :
    extractBlockVec
        (NormedSpace.exp (dt • augmentedBlockMatrix (p := p) L) *ᵥ stackBlockVec u c) 0 =
      NormedSpace.exp (dt • L) *ᵥ u +
        ∫ s in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - s) • L) *ᵥ
            (∑ j : Fin p, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) := by
  rw [extractBlockVec_exp_smul_augmentedBlockMatrix_zero, duhamelPolyForcing_eq]

end AugmentedDuhamel

/-! ### ETD-$s$ (Exponential Adams–Bashforth) Multistep Integrators -/

section ETDMultistep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical $j$-th ETD–Adams–Bashforth matrix weight $\gamma_j(Z)$, defined by expanding
$\theta(\theta + 1)\cdots(\theta + j - 1) / j!$ in the monomial basis:
$\gamma_j(Z) = \sum_{m=0}^{j} \frac{c(j, m) \, m!}{j!} \varphi_{m+1}(Z)$. -/
noncomputable def etdABWeight (j : ℕ) (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ m ∈ Finset.range (j + 1),
    (((ascPochhammer ℝ j).coeff m * (m.factorial : ℝ)) / (j.factorial : ℝ)) • phiSeries (m + 1) Z

/-- Definitional unfolding of `etdABWeight`. -/
theorem etdABWeight_def (j : ℕ) (Z : Matrix ι ι ℝ) :
    etdABWeight j Z =
      ∑ m ∈ Finset.range (j + 1),
        (((ascPochhammer ℝ j).coeff m * (m.factorial : ℝ)) / (j.factorial : ℝ)) •
          phiSeries (m + 1) Z := rfl

@[simp, grind =]
theorem etdABWeight_zero (Z : Matrix ι ι ℝ) : etdABWeight 0 Z = phiSeries 1 Z := by
  simp [etdABWeight]

@[simp, grind =]
theorem etdABWeight_one (Z : Matrix ι ι ℝ) : etdABWeight 1 Z = phiSeries 2 Z := by
  simp [etdABWeight, Finset.sum_range_succ]

/-- Explicit expansion of the third-order ETD–Adams–Bashforth weight:
$\gamma_2(Z) = \frac{1}{2} \varphi_2(Z) + \varphi_3(Z)$. -/
theorem etdABWeight_two (Z : Matrix ι ι ℝ) :
    etdABWeight 2 Z = (1 / 2 : ℝ) • phiSeries 2 Z + phiSeries 3 Z := by
  have hp : ascPochhammer ℝ 2 = X ^ 2 + X := by
    rw [ascPochhammer_succ_right, ascPochhammer_one]; simp [sq, mul_add]
  simp only [etdABWeight, hp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : (X ^ 2 + X : ℝ[X]).coeff 0 = 0 := by simp
  have hc1 : (X ^ 2 + X : ℝ[X]).coeff 1 = 1 := by simp [coeff_X_pow]
  have hc2 : (X ^ 2 + X : ℝ[X]).coeff 2 = 1 := by simp [coeff_X_pow, coeff_X]
  rw [hc0, hc1, hc2]; norm_num

private theorem continuous_exp_one_sub_smul_mulVec (Z : Matrix ι ι ℝ) (v : ι → ℝ) :
    Continuous fun θ : ℝ ↦ NormedSpace.exp ((1 - θ) • Z) *ᵥ v := by
  have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp ((1 - θ) • Z) := by
    open scoped Matrix.Norms.Operator in
    exact (differentiable_exp_smul_const ℝ Z).continuous.comp (continuous_const.sub continuous_id)
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
    (hexp.matrix_elem i l).mul continuous_const

/-- Bochner integral representation of `etdABWeight j Z *ᵥ v`:
$\gamma_j(Z) v = \int_0^1 \frac{\theta(\theta + 1)\cdots(\theta + j - 1)}{j!}
\exp((1 - \theta) Z) v\,d\theta$. -/
theorem etdABWeight_mulVec_eq_integral (j : ℕ) (Z : Matrix ι ι ℝ) (v : ι → ℝ) :
    etdABWeight j Z *ᵥ v =
      ∫ θ in (0 : ℝ)..1,
        ((ascPochhammer ℝ j).eval θ / (j.factorial : ℝ)) •
          (NormedSpace.exp ((1 - θ) • Z) *ᵥ v) := by
  have hdeg : (ascPochhammer ℝ j).natDegree ≤ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right]
      have h1 : (X + ((k : ℕ) : ℝ[X])).natDegree = 1 := by
        simpa [C_eq_natCast] using natDegree_X_add_C (k : ℝ)
      exact natDegree_mul_le.trans (by omega)
  have heval (θ : ℝ) : (ascPochhammer ℝ j).eval θ / (j.factorial : ℝ) =
      ∑ m ∈ Finset.range (j + 1),
        (((ascPochhammer ℝ j).coeff m * (m.factorial : ℝ)) / (j.factorial : ℝ)) *
          (θ ^ m / (m.factorial : ℝ)) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp
  rw [etdABWeight, Matrix.sum_mulVec]
  calc ∑ m ∈ Finset.range (j + 1),
        ((((ascPochhammer ℝ j).coeff m * (m.factorial : ℝ)) / (j.factorial : ℝ)) •
          phiSeries (m + 1) Z) *ᵥ v
      = ∑ m ∈ Finset.range (j + 1), ∫ θ in (0 : ℝ)..1,
          ((((ascPochhammer ℝ j).coeff m * (m.factorial : ℝ)) / (j.factorial : ℝ)) *
            (θ ^ m / (m.factorial : ℝ))) • (NormedSpace.exp ((1 - θ) • Z) *ᵥ v) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.smul_mulVec, matrix_phiSeries_succ_mulVec_eq_integral,
          ← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun θ _ ↦ smul_smul _ _ _
    _ = ∫ θ in (0 : ℝ)..1, ∑ m ∈ Finset.range (j + 1),
          ((((ascPochhammer ℝ j).coeff m * (m.factorial : ℝ)) / (j.factorial : ℝ)) *
            (θ ^ m / (m.factorial : ℝ))) • (NormedSpace.exp ((1 - θ) • Z) *ᵥ v) := by
        rw [intervalIntegral.integral_finsetSum]
        intro m _
        exact ((continuous_const.mul ((continuous_pow m).div_const _)).smul
          (continuous_exp_one_sub_smul_mulVec Z v)).intervalIntegrable 0 1
    _ = ∫ θ in (0 : ℝ)..1, ((ascPochhammer ℝ j).eval θ / (j.factorial : ℝ)) •
          (NormedSpace.exp ((1 - θ) • Z) *ᵥ v) :=
        intervalIntegral.integral_congr fun θ _ ↦ by rw [← Finset.sum_smul, heval]

/-- One step of the $s$-step ETD–Adams–Bashforth multistep integrator using Layer 3 iterated
backward differences `(backwardDiff (1 : ℤ))^[j]` of the forcing history `F : ℤ → ι → ℝ`. -/
noncomputable def etdMultistepUpdate (L : Matrix ι ι ℝ) (dt : ℝ) (s : ℕ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (dt • L) *ᵥ u +
    dt • ∑ j ∈ Finset.range s, etdABWeight j (dt • L) *ᵥ (backwardDiff (1 : ℤ))^[j] F n

/-- Definitional unfolding of `etdMultistepUpdate`. -/
theorem etdMultistepUpdate_def (L : Matrix ι ι ℝ) (dt : ℝ) (s : ℕ) (F : ℤ → ι → ℝ) :
    etdMultistepUpdate L dt s F = fun n u ↦
      NormedSpace.exp (dt • L) *ᵥ u +
        dt • ∑ j ∈ Finset.range s, etdABWeight j (dt • L) *ᵥ (backwardDiff (1 : ℤ))^[j] F n := rfl

@[simp, grind =]
theorem etdMultistepUpdate_apply (L : Matrix ι ι ℝ) (dt : ℝ) (s : ℕ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etdMultistepUpdate L dt s F n u =
      NormedSpace.exp (dt • L) *ᵥ u +
        dt • ∑ j ∈ Finset.range s, etdABWeight j (dt • L) *ᵥ (backwardDiff (1 : ℤ))^[j] F n := rfl

/-- One step of the first-order Exponential Euler (ETD1) method. -/
noncomputable def etd1Update (L : Matrix ι ι ℝ) (dt : ℝ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ F n)

/-- Definitional unfolding of `etd1Update`. -/
theorem etd1Update_def (L : Matrix ι ι ℝ) (dt : ℝ) (F : ℤ → ι → ℝ) :
    etd1Update L dt F = fun n u ↦
      NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ F n) := rfl

@[simp, grind =]
theorem etd1Update_apply (L : Matrix ι ι ℝ) (dt : ℝ) (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etd1Update L dt F n u =
      NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ F n) := rfl

/-- One step of the second-order ETD2 (ETD–Adams–Bashforth 2) method. -/
noncomputable def etd2Update (L : Matrix ι ι ℝ) (dt : ℝ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ F n) +
    dt • (phiSeries 2 (dt • L) *ᵥ (F n - F (n - 1)))

/-- Definitional unfolding of `etd2Update`. -/
theorem etd2Update_def (L : Matrix ι ι ℝ) (dt : ℝ) (F : ℤ → ι → ℝ) :
    etd2Update L dt F = fun n u ↦
      NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ F n) +
        dt • (phiSeries 2 (dt • L) *ᵥ (F n - F (n - 1))) := rfl

@[simp, grind =]
theorem etd2Update_apply (L : Matrix ι ι ℝ) (dt : ℝ) (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etd2Update L dt F n u =
      NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ F n) +
        dt • (phiSeries 2 (dt • L) *ᵥ (F n - F (n - 1))) := rfl

/-- `etdMultistepUpdate` with $s = 1$ coincides with `etd1Update`. -/
theorem etdMultistepUpdate_one (L : Matrix ι ι ℝ) (dt : ℝ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etdMultistepUpdate L dt 1 F n u = etd1Update L dt F n u := by simp

/-- `etdMultistepUpdate` with $s = 2$ coincides with `etd2Update`. -/
theorem etdMultistepUpdate_two (L : Matrix ι ι ℝ) (dt : ℝ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etdMultistepUpdate L dt 2 F n u = etd2Update L dt F n u := by
  simp only [etdMultistepUpdate_apply, etd2Update_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, etdABWeight_zero, etdABWeight_one, Function.iterate_zero_apply,
    Function.iterate_one, backwardDiff_apply, smul_add, add_assoc]

/-- Zero-step consistency of `etdMultistepUpdate`. -/
@[grind =]
theorem etdMultistepUpdate_zero_step (L : Matrix ι ι ℝ) (s : ℕ)
    (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) : etdMultistepUpdate L 0 s F n u = u := by simp

/-- Zero-step consistency of `etd1Update`. -/
@[grind =]
theorem etd1Update_zero_step (L : Matrix ι ι ℝ) (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etd1Update L 0 F n u = u := by simp

/-- Zero-step consistency of `etd2Update`. -/
@[grind =]
theorem etd2Update_zero_step (L : Matrix ι ι ℝ) (F : ℤ → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etd2Update L 0 F n u = u := by simp

/-- Exactness of `etdMultistepUpdate` on constant forcing for all $s \ge 1$. -/
theorem etdMultistepUpdate_const_forcing (L : Matrix ι ι ℝ) (dt : ℝ) {s : ℕ} (hs : 1 ≤ s)
    (c : ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etdMultistepUpdate L dt s (fun _ ↦ c) n u =
      NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ c) := by
  rw [etdMultistepUpdate_apply]
  congr 1; congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [backwardDiff_iter_succ_const, Pi.zero_apply, Matrix.mulVec_zero]
  · intro h0; exact (h0 (Finset.mem_range.mpr hs)).elim

private theorem ascPochhammer_eval_sub_one (j : ℕ) (θ : ℝ) :
    (ascPochhammer ℝ (j + 1)).eval θ - (ascPochhammer ℝ (j + 1)).eval (θ - 1) =
      ((j + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval θ := by
  have h1 := ascPochhammer_succ_eval (S := ℝ) j θ
  have h2 : (ascPochhammer ℝ (j + 1)).eval (θ - 1) = (θ - 1) * (ascPochhammer ℝ j).eval θ := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      sub_add_cancel]
  rw [h1, h2]; push_cast; ring

private theorem polynomial_eq_zero_of_backwardDiff_eq_zero {Q : ℝ[X]}
    (hdiff : ∀ θ : ℝ, Q.eval θ - Q.eval (θ - 1) = 0) (h0 : Q.eval 0 = 0) : Q = 0 := by
  have hnat : ∀ k : ℕ, Q.eval (k : ℝ) = 0 := fun k ↦ by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk := hdiff ((k + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one] at hk ⊢
      rw [add_sub_cancel_right] at hk
      linarith
  by_contra hQ
  have hsub : (Set.range (Nat.cast : ℕ → ℝ)) ⊆ (Q.roots.toFinset : Set ℝ) := by
    rintro _ ⟨k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
    exact hnat k
  exact Set.infinite_range_of_injective Nat.cast_injective
    ((Q.roots.toFinset.finite_toSet).subset hsub)

private theorem degree_sub_comp_X_sub_one_lt {s : ℕ} {P : ℝ[X]}
    (hP : P.degree < ((s + 1 : ℕ) : WithBot ℕ)) :
    (P - P.comp (X - 1)).degree < (s : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  by_cases hP0 : P = 0
  · subst hP0; simp
  · have hnd : P.natDegree ≤ s := by
      rw [degree_eq_natDegree hP0] at hP
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hP)
    have hx1_deg : (X - 1 : ℝ[X]).natDegree = 1 := by
      simpa [sub_eq_add_neg] using natDegree_X_add_C (-1 : ℝ)
    have hcomp_deg : (P.comp (X - 1)).natDegree = P.natDegree := by
      rw [natDegree_comp, hx1_deg, mul_one]
    rw [coeff_sub]
    rcases lt_or_eq_of_le (hnd.trans hm) with hlt | heq
    · rw [coeff_eq_zero_of_natDegree_lt hlt,
        coeff_eq_zero_of_natDegree_lt (hcomp_deg.symm ▸ hlt), sub_self]
    · have hx1_mon : (X - 1 : ℝ[X]).Monic := by
        simpa [sub_eq_add_neg] using monic_X_add_C (-1 : ℝ)
      have hlc : (P.comp (X - 1)).leadingCoeff = P.leadingCoeff := by
        rw [leadingCoeff_comp (by rw [hx1_deg]; norm_num), hx1_mon.leadingCoeff, one_pow, mul_one]
      have hcm : (P.comp (X - 1)).coeff m = P.coeff m := by
        simpa [leadingCoeff, hcomp_deg, heq] using hlc
      rw [hcm, sub_self]

private theorem eval_add_eq_sum_ascPochhammer_backwardDiff {s : ℕ} {P : ℝ[X]}
    (hP : P.degree < (s : WithBot ℕ)) (n : ℤ) (θ : ℝ) :
    P.eval ((n : ℝ) + θ) =
      ∑ j ∈ Finset.range s,
        ((ascPochhammer ℝ j).eval θ / (j.factorial : ℝ)) *
          ((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) := by
  induction s generalizing P θ with
  | zero =>
    have hP0 : P = 0 := by
      by_contra hne
      have h0 : (0 : WithBot ℕ) ≤ P.degree := by
        rw [degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge h0 hP
    subst hP0; simp
  | succ s ih =>
    let Q : ℝ[X] := P.comp (C (n : ℝ) + X) -
      ∑ j ∈ Finset.range (s + 1),
        C (((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) / (j.factorial : ℝ)) * ascPochhammer ℝ j
    suffices hQ : Q = 0 by
      have hev : Q.eval θ = 0 := by rw [hQ, eval_zero]
      simp only [Q, eval_sub, eval_comp, eval_add, eval_C, eval_X, eval_finsetSum, eval_mul] at hev
      rw [sub_eq_zero.mp hev]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine polynomial_eq_zero_of_backwardDiff_eq_zero (fun x ↦ ?_) ?_
    · let R : ℝ[X] := P - P.comp (X - 1)
      have hR_eval (y : ℝ) : R.eval y = backwardDiff (1 : ℝ) P.eval y := by
        simp [R, backwardDiff_apply]
      have hih := ih (degree_sub_comp_X_sub_one_lt hP) x
      have hR_iter (j : ℕ) : (backwardDiff (1 : ℝ))^[j] (fun y ↦ R.eval y) (n : ℝ) =
          (backwardDiff (1 : ℝ))^[j + 1] (fun y ↦ P.eval y) (n : ℝ) := by
        rw [show (fun y ↦ R.eval y) = backwardDiff (1 : ℝ) (fun y ↦ P.eval y) from funext hR_eval,
          ← Function.iterate_succ_apply]
      have hsum_diff :
          (∑ j ∈ Finset.range (s + 1),
              ((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) / (j.factorial : ℝ) *
                ((ascPochhammer ℝ j).eval x - (ascPochhammer ℝ j).eval (x - 1))) =
            ∑ j ∈ Finset.range s, ((ascPochhammer ℝ j).eval x / (j.factorial : ℝ)) *
              ((backwardDiff (1 : ℝ))^[j + 1] P.eval (n : ℝ)) := by
        rw [Finset.sum_range_succ']
        simp only [ascPochhammer_zero, eval_one, sub_self, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ascPochhammer_eval_sub_one, Nat.factorial_succ, Nat.cast_mul]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        field_simp
      simp only [Q, eval_sub, eval_comp, eval_add, eval_C, eval_X, eval_finsetSum, eval_mul]
      have hP_diff : P.eval ((n : ℝ) + x) - P.eval ((n : ℝ) + (x - 1)) = R.eval ((n : ℝ) + x) := by
        rw [hR_eval, backwardDiff_apply, add_sub_assoc]
      have hsub_sum :
          (∑ j ∈ Finset.range (s + 1),
              ((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) / (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval x) -
            (∑ j ∈ Finset.range (s + 1),
              ((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) / (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval (x - 1)) =
            ∑ j ∈ Finset.range s, ((ascPochhammer ℝ j).eval x / (j.factorial : ℝ)) *
              ((backwardDiff (1 : ℝ))^[j + 1] P.eval (n : ℝ)) := by
        rw [← Finset.sum_sub_distrib, ← hsum_diff]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hgoal : (P.eval ((n : ℝ) + x) - P.eval ((n : ℝ) + (x - 1))) -
          ((∑ j ∈ Finset.range (s + 1),
              ((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) / (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval x) -
            (∑ j ∈ Finset.range (s + 1),
              ((backwardDiff (1 : ℝ))^[j] P.eval (n : ℝ)) / (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval (x - 1))) = 0 := by
        rw [hP_diff, hsub_sum, hih]
        exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ congrArg _ (hR_iter j))
      linarith
    · simp only [Q, eval_sub, eval_comp, eval_add, eval_C, eval_X, eval_finsetSum, eval_mul,
        add_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; rw [ascPochhammer_ne_zero_eval_zero (S := ℝ) hj, mul_zero]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos s))).elim

private theorem backwardDiff_int_cast_pow (k j : ℕ) (n : ℤ) :
    (backwardDiff (1 : ℤ))^[j] (fun m : ℤ ↦ (m : ℝ) ^ k) n =
      (backwardDiff (1 : ℝ))^[j] (fun x : ℝ ↦ x ^ k) (n : ℝ) := by
  rw [backwardDiff_iter_eq_sum_range, backwardDiff_iter_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [nsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_natCast]

/-- **General ETD–Adams–Bashforth Polynomial-Forcing Exactness**: for every step count
$s \in \mathbb{N}$, matrix $L$, step size $\Delta t \in \mathbb{R}$, integer step index
$n \in \mathbb{Z}$, and polynomial forcing $F(t) = \sum_{k=0}^{s-1} t^k c_k$ of degree $< s$,
`etdMultistepUpdate` reproduces the exact Duhamel integral over $[0, \Delta t]$. -/
theorem etdMultistepUpdate_poly_forcing (L : Matrix ι ι ℝ) (dt : ℝ) (s : ℕ)
    (c : Fin s → ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etdMultistepUpdate L dt s
        (fun m : ℤ ↦ ∑ k : Fin s, (((m : ℝ) * dt) ^ (k : ℕ)) • c k) n u =
      NormedSpace.exp (dt • L) *ᵥ u +
        ∫ τ in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - τ) • L) *ᵥ
            (∑ k : Fin s, ((((n : ℝ) * dt + τ) ^ (k : ℕ))) • c k) := by
  by_cases hdt : dt = 0
  · subst hdt; simp
  · rw [etdMultistepUpdate_apply]
    congr 1
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ NormedSpace.exp ((dt - τ) • L) *ᵥ
        (∑ k : Fin s, (((n : ℝ) * dt + τ) ^ (k : ℕ)) • c k))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := dt) hdt
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ τ in (0 : ℝ)..dt, NormedSpace.exp ((dt - τ) • L) *ᵥ
          (∑ k : Fin s, (((n : ℝ) * dt + τ) ^ (k : ℕ)) • c k) =
        dt • ∫ θ in (0 : ℝ)..1, NormedSpace.exp ((1 - θ) • (dt • L)) *ᵥ
          (∑ k : Fin s, (((n : ℝ) * dt + dt * θ) ^ (k : ℕ)) • c k) := by
      rw [← smul_inv_smul₀ hdt (∫ τ in (0 : ℝ)..dt, _), ← hcomp]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show dt - dt * θ = (1 - θ) * dt by ring, mul_smul]
    rw [hsubst]
    congr 1
    have hdiff_eq (j : ℕ) :
        (backwardDiff (1 : ℤ))^[j]
            (fun m : ℤ ↦ ∑ k : Fin s, (((m : ℝ) * dt) ^ (k : ℕ)) • c k) n =
          ∑ k : Fin s,
            (((backwardDiff (1 : ℝ))^[j] (fun x : ℝ ↦ x ^ (k : ℕ)) (n : ℝ)) *
              dt ^ (k : ℕ)) • c k := by
      have hfun : (fun m : ℤ ↦ ∑ k : Fin s, (((m : ℝ) * dt) ^ (k : ℕ)) • c k) =
          ∑ k : Fin s, fun m : ℤ ↦ ((m : ℝ) ^ (k : ℕ)) • (dt ^ (k : ℕ) • c k) := by
        ext m i; simp [mul_pow, mul_smul]
      rw [hfun, backwardDiff_iter_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [backwardDiff_iter_eq_sum_range, ← backwardDiff_int_cast_pow,
        backwardDiff_iter_eq_sum_range, ← smul_smul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [nsmul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      push_cast; congr 1; ring
    calc ∑ j ∈ Finset.range s, etdABWeight j (dt • L) *ᵥ
            (backwardDiff (1 : ℤ))^[j]
              (fun m : ℤ ↦ ∑ k : Fin s, (((m : ℝ) * dt) ^ (k : ℕ)) • c k) n
        = ∑ j ∈ Finset.range s, ∫ θ in (0 : ℝ)..1,
            ((ascPochhammer ℝ j).eval θ / (j.factorial : ℝ)) •
              (NormedSpace.exp ((1 - θ) • (dt • L)) *ᵥ
                (backwardDiff (1 : ℤ))^[j]
                  (fun m : ℤ ↦ ∑ k : Fin s, (((m : ℝ) * dt) ^ (k : ℕ)) • c k) n) :=
          Finset.sum_congr rfl fun j _ ↦ etdABWeight_mulVec_eq_integral j (dt • L) _
      _ = ∫ θ in (0 : ℝ)..1, ∑ j ∈ Finset.range s,
            ((ascPochhammer ℝ j).eval θ / (j.factorial : ℝ)) •
              (NormedSpace.exp ((1 - θ) • (dt • L)) *ᵥ
                (backwardDiff (1 : ℤ))^[j]
                  (fun m : ℤ ↦ ∑ k : Fin s, (((m : ℝ) * dt) ^ (k : ℕ)) • c k) n) := by
          rw [intervalIntegral.integral_finsetSum]
          intro j _
          exact (((ascPochhammer ℝ j).continuous.div_const _).smul
            (continuous_exp_one_sub_smul_mulVec (dt • L) _)).intervalIntegrable 0 1
      _ = ∫ θ in (0 : ℝ)..1, NormedSpace.exp ((1 - θ) • (dt • L)) *ᵥ
            (∑ k : Fin s, (((n : ℝ) * dt + dt * θ) ^ (k : ℕ)) • c k) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          simp_rw [hdiff_eq, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          have hdeg : (X ^ (k : ℕ) : ℝ[X]).degree < (s : WithBot ℕ) := by
            rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr k.isLt
          have hinterp := eval_add_eq_sum_ascPochhammer_backwardDiff hdeg n θ
          simp only [eval_pow, eval_X] at hinterp
          calc ∑ j ∈ Finset.range s, (ascPochhammer ℝ j).eval θ / (j.factorial : ℝ) *
                ((backwardDiff (1 : ℝ))^[j] (fun x : ℝ ↦ x ^ (k : ℕ)) (n : ℝ) * dt ^ (k : ℕ))
              = (∑ j ∈ Finset.range s, (ascPochhammer ℝ j).eval θ / (j.factorial : ℝ) *
                  (backwardDiff (1 : ℝ))^[j] (fun x : ℝ ↦ x ^ (k : ℕ)) (n : ℝ)) *
                dt ^ (k : ℕ) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ((n : ℝ) + θ) ^ (k : ℕ) * dt ^ (k : ℕ) := by rw [← hinterp]
            _ = ((n : ℝ) * dt + dt * θ) ^ (k : ℕ) := by rw [← mul_pow]; congr 1; ring

/-- Exactness of `etd2Update` on affine-in-time forcing $F(m) = c_0 + (m \Delta t) c_1$. -/
theorem etd2Update_affine_forcing (L : Matrix ι ι ℝ) (dt : ℝ) (c₀ c₁ : ι → ℝ)
    (n : ℤ) (u : ι → ℝ) :
    etd2Update L dt (fun m : ℤ ↦ c₀ + ((m : ℝ) * dt) • c₁) n u =
      NormedSpace.exp (dt • L) *ᵥ u +
        ∫ τ in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - τ) • L) *ᵥ (c₀ + ((n : ℝ) * dt + τ) • c₁) := by
  have h := etdMultistepUpdate_poly_forcing L dt 2 ![c₀, c₁] n u
  rw [etdMultistepUpdate_two] at h
  simpa [Fin.sum_univ_two] using h

/-- Exactness of three-step ETD–Adams–Bashforth (`s = 3`) on quadratic-in-time forcing. -/
theorem etdMultistepUpdate_three_quadratic_forcing (L : Matrix ι ι ℝ) (dt : ℝ)
    (c₀ c₁ c₂ : ι → ℝ) (n : ℤ) (u : ι → ℝ) :
    etdMultistepUpdate L dt 3
        (fun m : ℤ ↦ c₀ + ((m : ℝ) * dt) • c₁ + (((m : ℝ) * dt) ^ 2) • c₂) n u =
      NormedSpace.exp (dt • L) *ᵥ u +
        ∫ τ in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - τ) • L) *ᵥ
            (c₀ + ((n : ℝ) * dt + τ) • c₁ + (((n : ℝ) * dt + τ) ^ 2) • c₂) := by
  have h := etdMultistepUpdate_poly_forcing L dt 3 ![c₀, c₁, c₂] n u
  simpa [Fin.sum_univ_three, add_assoc] using h

end ETDMultistep

/-! ### Cox–Matthews ETDRK4 Scheme -/

section ETDRK4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cox–Matthews ETDRK4 weight matrix $\alpha(Z) = \varphi_1(Z) - 3\varphi_2(Z) + 4\varphi_3(Z)$. -/
noncomputable def etdrk4Alpha (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  phiSeries 1 Z - (3 : ℝ) • phiSeries 2 Z + (4 : ℝ) • phiSeries 3 Z

/-- Definitional unfolding of `etdrk4Alpha`. -/
theorem etdrk4Alpha_def :
    etdrk4Alpha (ι := ι) =
      fun Z ↦ phiSeries 1 Z - (3 : ℝ) • phiSeries 2 Z + (4 : ℝ) • phiSeries 3 Z := rfl

@[simp, grind =]
theorem etdrk4Alpha_apply (Z : Matrix ι ι ℝ) :
    etdrk4Alpha Z = phiSeries 1 Z - (3 : ℝ) • phiSeries 2 Z + (4 : ℝ) • phiSeries 3 Z := rfl

/-- Cox–Matthews ETDRK4 weight matrix $\beta(Z) = 2\varphi_2(Z) - 4\varphi_3(Z)$. -/
noncomputable def etdrk4Beta (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • phiSeries 2 Z - (4 : ℝ) • phiSeries 3 Z

/-- Definitional unfolding of `etdrk4Beta`. -/
theorem etdrk4Beta_def :
    etdrk4Beta (ι := ι) = fun Z ↦ (2 : ℝ) • phiSeries 2 Z - (4 : ℝ) • phiSeries 3 Z := rfl

@[simp, grind =]
theorem etdrk4Beta_apply (Z : Matrix ι ι ℝ) :
    etdrk4Beta Z = (2 : ℝ) • phiSeries 2 Z - (4 : ℝ) • phiSeries 3 Z := rfl

/-- Cox–Matthews ETDRK4 weight matrix $\gamma(Z) = -\varphi_2(Z) + 4\varphi_3(Z)$. -/
noncomputable def etdrk4Gamma (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -phiSeries 2 Z + (4 : ℝ) • phiSeries 3 Z

/-- Definitional unfolding of `etdrk4Gamma`. -/
theorem etdrk4Gamma_def :
    etdrk4Gamma (ι := ι) = fun Z ↦ -phiSeries 2 Z + (4 : ℝ) • phiSeries 3 Z := rfl

@[simp, grind =]
theorem etdrk4Gamma_apply (Z : Matrix ι ι ℝ) :
    etdrk4Gamma Z = -phiSeries 2 Z + (4 : ℝ) • phiSeries 3 Z := rfl

/-- Stiff order-$1$ identity for ETDRK4: $\alpha(Z) + 2\beta(Z) + \gamma(Z) = \varphi_1(Z)$. -/
theorem etdrk4Alpha_add_two_beta_add_gamma (Z : Matrix ι ι ℝ) :
    etdrk4Alpha Z + (2 : ℝ) • etdrk4Beta Z + etdrk4Gamma Z = phiSeries 1 Z := by
  rw [etdrk4Alpha_apply, etdrk4Beta_apply, etdrk4Gamma_apply]; module

/-- Stiff order-$2$ identity for ETDRK4: $\beta(Z) + \gamma(Z) = \varphi_2(Z)$. -/
theorem etdrk4Beta_add_gamma (Z : Matrix ι ι ℝ) :
    etdrk4Beta Z + etdrk4Gamma Z = phiSeries 2 Z := by
  rw [etdrk4Beta_apply, etdrk4Gamma_apply]; module

/-- Stiff order-$3$ identity for ETDRK4:
$\frac{1}{4}\beta(Z) + \frac{1}{2}\gamma(Z) = \varphi_3(Z)$. -/
theorem etdrk4_stiff_order_three (Z : Matrix ι ι ℝ) :
    (1 / 4 : ℝ) • etdrk4Beta Z + (1 / 2 : ℝ) • etdrk4Gamma Z = phiSeries 3 Z := by
  rw [etdrk4Beta_apply, etdrk4Gamma_apply]; module

/-- Evaluation of `etdrk4Alpha` at $Z = 0$: $\alpha(0) = \frac{1}{6} I$. -/
@[grind =]
theorem etdrk4Alpha_zero : etdrk4Alpha (0 : Matrix ι ι ℝ) = (1 / 6 : ℝ) • 1 := by
  rw [etdrk4Alpha_apply, phiSeries_apply_zero_of_algebra ℝ 1,
    phiSeries_apply_zero_of_algebra ℝ 2, phiSeries_apply_zero_of_algebra ℝ 3]
  norm_num [Nat.factorial]; module

/-- Evaluation of `etdrk4Beta` at $Z = 0$: $\beta(0) = \frac{1}{3} I$. -/
@[grind =]
theorem etdrk4Beta_zero : etdrk4Beta (0 : Matrix ι ι ℝ) = (1 / 3 : ℝ) • 1 := by
  rw [etdrk4Beta_apply, phiSeries_apply_zero_of_algebra ℝ 2, phiSeries_apply_zero_of_algebra ℝ 3]
  norm_num [Nat.factorial]; module

/-- Evaluation of `etdrk4Gamma` at $Z = 0$: $\gamma(0) = \frac{1}{6} I$. -/
@[grind =]
theorem etdrk4Gamma_zero : etdrk4Gamma (0 : Matrix ι ι ℝ) = (1 / 6 : ℝ) • 1 := by
  rw [etdrk4Gamma_apply, phiSeries_apply_zero_of_algebra ℝ 2, phiSeries_apply_zero_of_algebra ℝ 3]
  norm_num [Nat.factorial]; module

/-- First internal midpoint stage $a$ of the Cox–Matthews ETDRK4 scheme. -/
noncomputable def etdrk4StageA (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp ((dt / 2) • L) *ᵥ u + (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ N t u)

/-- Definitional unfolding of `etdrk4StageA`. -/
theorem etdrk4StageA_def (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) :
    etdrk4StageA L N = fun t dt u ↦
      NormedSpace.exp ((dt / 2) • L) *ᵥ u + (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ N t u) := rfl

@[simp, grind =]
theorem etdrk4StageA_apply (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) :
    etdrk4StageA L N t dt u =
      NormedSpace.exp ((dt / 2) • L) *ᵥ u + (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ N t u) := rfl

/-- Second internal midpoint stage $b$ of the Cox–Matthews ETDRK4 scheme. -/
noncomputable def etdrk4StageB (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp ((dt / 2) • L) *ᵥ u +
    (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ N (t + dt / 2) (etdrk4StageA L N t dt u))

/-- Definitional unfolding of `etdrk4StageB`. -/
theorem etdrk4StageB_def (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) :
    etdrk4StageB L N = fun t dt u ↦
      NormedSpace.exp ((dt / 2) • L) *ᵥ u +
        (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ N (t + dt / 2) (etdrk4StageA L N t dt u)) := rfl

@[simp, grind =]
theorem etdrk4StageB_apply (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) :
    etdrk4StageB L N t dt u =
      NormedSpace.exp ((dt / 2) • L) *ᵥ u +
        (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ N (t + dt / 2) (etdrk4StageA L N t dt u)) := rfl

/-- Third internal endpoint stage $c$ of the Cox–Matthews ETDRK4 scheme. -/
noncomputable def etdrk4StageC (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp ((dt / 2) • L) *ᵥ etdrk4StageA L N t dt u +
    (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ
      ((2 : ℝ) • N (t + dt / 2) (etdrk4StageB L N t dt u) - N t u))

/-- Definitional unfolding of `etdrk4StageC`. -/
theorem etdrk4StageC_def (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) :
    etdrk4StageC L N = fun t dt u ↦
      NormedSpace.exp ((dt / 2) • L) *ᵥ etdrk4StageA L N t dt u +
        (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ
          ((2 : ℝ) • N (t + dt / 2) (etdrk4StageB L N t dt u) - N t u)) := rfl

@[simp, grind =]
theorem etdrk4StageC_apply (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) :
    etdrk4StageC L N t dt u =
      NormedSpace.exp ((dt / 2) • L) *ᵥ etdrk4StageA L N t dt u +
        (dt / 2) • (phiSeries 1 ((dt / 2) • L) *ᵥ
          ((2 : ℝ) • N (t + dt / 2) (etdrk4StageB L N t dt u) - N t u)) := rfl

/-- One step of the Cox–Matthews fourth-order Exponential Time Differencing Runge–Kutta (ETDRK4)
scheme for $u'(t) = L u(t) + N(t, u(t))$. -/
noncomputable def etdrk4Update (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (dt • L) *ᵥ u +
    dt • (etdrk4Alpha (dt • L) *ᵥ N t u +
      etdrk4Beta (dt • L) *ᵥ
        (N (t + dt / 2) (etdrk4StageA L N t dt u) + N (t + dt / 2) (etdrk4StageB L N t dt u)) +
      etdrk4Gamma (dt • L) *ᵥ N (t + dt) (etdrk4StageC L N t dt u))

/-- Definitional unfolding of `etdrk4Update`. -/
theorem etdrk4Update_def (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) :
    etdrk4Update L N = fun t dt u ↦
      NormedSpace.exp (dt • L) *ᵥ u +
        dt • (etdrk4Alpha (dt • L) *ᵥ N t u +
          etdrk4Beta (dt • L) *ᵥ
            (N (t + dt / 2) (etdrk4StageA L N t dt u) + N (t + dt / 2) (etdrk4StageB L N t dt u)) +
          etdrk4Gamma (dt • L) *ᵥ N (t + dt) (etdrk4StageC L N t dt u)) := rfl

@[simp, grind =]
theorem etdrk4Update_apply (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t dt : ℝ) (u : ι → ℝ) :
    etdrk4Update L N t dt u =
      NormedSpace.exp (dt • L) *ᵥ u +
        dt • (etdrk4Alpha (dt • L) *ᵥ N t u +
          etdrk4Beta (dt • L) *ᵥ
            (N (t + dt / 2) (etdrk4StageA L N t dt u) + N (t + dt / 2) (etdrk4StageB L N t dt u)) +
          etdrk4Gamma (dt • L) *ᵥ N (t + dt) (etdrk4StageC L N t dt u)) := rfl

@[grind =]
theorem etdrk4StageA_zero_step (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (u : ι → ℝ) : etdrk4StageA L N t 0 u = u := by simp

@[grind =]
theorem etdrk4StageB_zero_step (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (u : ι → ℝ) : etdrk4StageB L N t 0 u = u := by simp

@[grind =]
theorem etdrk4StageC_zero_step (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (u : ι → ℝ) : etdrk4StageC L N t 0 u = u := by simp

/-- Zero-step consistency of `etdrk4Update`. -/
@[grind =]
theorem etdrk4Update_zero_step (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (u : ι → ℝ) : etdrk4Update L N t 0 u = u := by simp

/-- At $L = 0$, `etdrk4StageA` reduces to the RK4 midpoint predictor
$u + \frac{\Delta t}{2} k_1$. -/
theorem etdrk4StageA_zero_linear (N : ℝ → (ι → ℝ) → (ι → ℝ)) (t dt : ℝ) (u : ι → ℝ) :
    etdrk4StageA (0 : Matrix ι ι ℝ) N t dt u = u + (dt / 2) • rk4Stage1 N t u := by
  simp [etdrk4StageA_apply, phiSeries_apply_zero_of_algebra ℝ 1]

/-- At $L = 0$, `etdrk4StageB` reduces to the RK4 midpoint predictor
$u + \frac{\Delta t}{2} k_2$. -/
theorem etdrk4StageB_zero_linear (N : ℝ → (ι → ℝ) → (ι → ℝ)) (t dt : ℝ) (u : ι → ℝ) :
    etdrk4StageB (0 : Matrix ι ι ℝ) N t dt u = u + (dt / 2) • rk4Stage2 N dt t u := by
  simp [etdrk4StageB_apply, phiSeries_apply_zero_of_algebra ℝ 1]

/-- At $L = 0$, `etdrk4StageC` reduces to the RK4 endpoint predictor $u + \Delta t \, k_3$. -/
theorem etdrk4StageC_zero_linear (N : ℝ → (ι → ℝ) → (ι → ℝ)) (t dt : ℝ) (u : ι → ℝ) :
    etdrk4StageC (0 : Matrix ι ι ℝ) N t dt u = u + dt • rk4Stage3 N dt t u := by
  rw [etdrk4StageC_apply, etdrk4StageA_zero_linear, etdrk4StageB_zero_linear, smul_zero,
    NormedSpace.exp_zero, Matrix.one_mulVec, phiSeries_apply_zero_of_algebra ℝ 1]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Matrix.one_mulVec, rk4Stage3_apply,
    rk4Stage1_apply]
  module

/-- **Exact $L = 0$ Reduction to Classical RK4**: when the linear operator vanishes, the
Cox–Matthews ETDRK4 step coincides identically with Layer 3 `rk4Step`. -/
theorem etdrk4Update_zero_linear (N : ℝ → (ι → ℝ) → (ι → ℝ)) (t dt : ℝ) (u : ι → ℝ) :
    etdrk4Update (0 : Matrix ι ι ℝ) N t dt u = rk4Step N dt t u := by
  rw [etdrk4Update_apply, etdrk4StageA_zero_linear, etdrk4StageB_zero_linear,
    etdrk4StageC_zero_linear, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec,
    etdrk4Alpha_zero, etdrk4Beta_zero, etdrk4Gamma_zero]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, rk4Step_apply, rk4Increment_apply,
    rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]
  module

/-- Exactness of `etdrk4Update` on constant forcing $N(s, z) \equiv c$. -/
theorem etdrk4Update_const_forcing (L : Matrix ι ι ℝ) (c : ι → ℝ) (t dt : ℝ) (u : ι → ℝ) :
    etdrk4Update L (fun _ _ ↦ c) t dt u =
      NormedSpace.exp (dt • L) *ᵥ u + dt • (phiSeries 1 (dt • L) *ᵥ c) := by
  rw [etdrk4Update_apply]
  congr 1; congr 1
  calc etdrk4Alpha (dt • L) *ᵥ c + etdrk4Beta (dt • L) *ᵥ (c + c) + etdrk4Gamma (dt • L) *ᵥ c
      = (etdrk4Alpha (dt • L) + (2 : ℝ) • etdrk4Beta (dt • L) + etdrk4Gamma (dt • L)) *ᵥ c := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, two_smul]
    _ = phiSeries 1 (dt • L) *ᵥ c := by rw [etdrk4Alpha_add_two_beta_add_gamma]

/-- **Exactness of ETDRK4 on Arbitrary Quadratic-in-Time Non-Autonomous Forcing**: for every
matrix $L$, time $t$, step size $\Delta t$, state $u$, and coefficient vectors $c_0, c_1, c_2$,
one step of `etdrk4Update` on $N(s, z) = c_0 + (s - t) c_1 + \frac{(s - t)^2}{2} c_2$ reproduces
the exact Duhamel integral over $[0, \Delta t]$. -/
theorem etdrk4Update_quadratic_forcing (L : Matrix ι ι ℝ) (c₀ c₁ c₂ : ι → ℝ)
    (t dt : ℝ) (u : ι → ℝ) :
    etdrk4Update L (fun s _ ↦ c₀ + (s - t) • c₁ + ((s - t) ^ 2 / 2) • c₂) t dt u =
      NormedSpace.exp (dt • L) *ᵥ u +
        ∫ s in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - s) • L) *ᵥ (c₀ + s • c₁ + (s ^ 2 / 2) • c₂) := by
  have hduh := duhamelPolyForcing_eq L 3 dt ![c₀, c₁, c₂]
  have hsum_in (s : ℝ) :
      (∑ j : Fin 3, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • (![c₀, c₁, c₂] : Fin 3 → ι → ℝ) j) =
        c₀ + s • c₁ + (s ^ 2 / 2) • c₂ := by
    simp [Fin.sum_univ_three, Nat.factorial]
  have hsum_out :
      (∑ j : Fin 3, (dt ^ ((j : ℕ) + 1)) • (phiSeries ((j : ℕ) + 1) (dt • L) *ᵥ
            (![c₀, c₁, c₂] : Fin 3 → ι → ℝ) j)) =
        dt • (phiSeries 1 (dt • L) *ᵥ c₀) + (dt ^ 2) • (phiSeries 2 (dt • L) *ᵥ c₁) +
          (dt ^ 3) • (phiSeries 3 (dt • L) *ᵥ c₂) := by
    simp [Fin.sum_univ_three]
  simp_rw [hsum_in] at hduh
  rw [hsum_out] at hduh
  rw [hduh, etdrk4Update_apply]
  congr 1
  simp only [sub_self, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_sub_cancel_left]
  have hmid : (c₀ + (dt / 2) • c₁ + ((dt / 2) ^ 2 / 2) • c₂) +
      (c₀ + (dt / 2) • c₁ + ((dt / 2) ^ 2 / 2) • c₂) =
      (2 : ℝ) • c₀ + dt • c₁ + (dt ^ 2 / 4) • c₂ := by module
  rw [hmid, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M *ᵥ c₀) (etdrk4Alpha_add_two_beta_add_gamma (dt • L))
  have h2 := congrArg (fun M : Matrix ι ι ℝ ↦ M *ᵥ c₁) (etdrk4Beta_add_gamma (dt • L))
  have h3 := congrArg (fun M : Matrix ι ι ℝ ↦ M *ᵥ c₂) (etdrk4_stiff_order_three (dt • L))
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec] at h1 h2 h3
  rw [← h1, ← h2, ← h3]
  module

end ETDRK4

/-! ### Nontriviality and Separation Witnesses -/

section Witnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exp_one_matrix_eq_smul :
    NormedSpace.exp (1 : Matrix ι ι ℝ) = (Real.exp 1) • (1 : Matrix ι ι ℝ) := by
  have h := hasSum_matrix_phiSeries 0 (1 : Matrix ι ι ℝ)
  rw [matrix_phiSeries_zero] at h
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (1 : Matrix ι ι ℝ) ^ k)
      ((Real.exp 1) • (1 : Matrix ι ι ℝ)) := by
    have hre : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹)) (Real.exp 1) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, smul_eq_mul, one_pow] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) (1 : ℝ)).hasSum
    convert hre.smul_const (1 : Matrix ι ι ℝ) using 1
    funext k
    rw [one_pow, ← inv_natCast_smul_eq ℝ ℚ k.factorial (1 : Matrix ι ι ℝ)]
  exact h.unique h1

variable [Nontrivial ι]

/-- Non-vanishing witness for the Sidje / Al-Mohy–Higham augmented exponential on any nontrivial
finite index type `ι`: there exists `A ≠ 0` such that block `(0, 1)` of
`exp (augmentedBlockMatrix (p := 3) A)` equals `phiSeries 1 A` and is nonzero. -/
theorem exists_augmentedBlockMatrix_exp_ne_zero :
    ∃ A : Matrix ι ι ℝ, A ≠ 0 ∧
      extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := 3) A)) 0 1 = phiSeries 1 A ∧
      extractBlock (NormedSpace.exp (augmentedBlockMatrix (p := 3) A)) 0 1 ≠ 0 := by
  refine ⟨1, one_ne_zero, extractBlock_exp_augmentedBlockMatrix_zero_col 3 1 1, ?_⟩
  rw [extractBlock_exp_augmentedBlockMatrix_zero_col, Fin.val_one]
  intro h0
  have hrec := matrix_mul_phiSeries_succ 0 (1 : Matrix ι ι ℝ)
  rw [zero_add, h0, mul_zero, matrix_phiSeries_zero, exp_one_matrix_eq_smul, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul] at hrec
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hent := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) hrec
  simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hent
  have hgt : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
  linarith

/-- Separation witness on any nontrivial finite index type `ι`: the third-order
ETD–Adams–Bashforth weight $\gamma_2(0) = \frac{5}{12} I$ differs from $\varphi_3(0) =
\frac{1}{6} I$. -/
theorem etdABWeight_two_zero_ne_phiSeries_three_zero :
    etdABWeight 2 (0 : Matrix ι ι ℝ) ≠ phiSeries 3 (0 : Matrix ι ι ℝ) := by
  rw [etdABWeight_two, phiSeries_apply_zero_of_algebra ℝ 2, phiSeries_apply_zero_of_algebra ℝ 3]
  intro heq
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hent := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) heq
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Nat.factorial] at hent
  norm_num at hent

/-- Separation witness on any nontrivial finite index type `ι`: there exists a nonzero linear
operator `L` for which `etdrk4Update` strictly differs from `rk4Step`. -/
theorem exists_etdrk4Update_ne_rk4Step :
    ∃ (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) (t dt : ℝ) (u : ι → ℝ),
      L ≠ 0 ∧ etdrk4Update L N t dt u ≠ rk4Step N dt t u := by
  refine ⟨1, fun _ _ ↦ 0, 0, 1, fun _ ↦ 1, one_ne_zero, ?_⟩
  rw [etdrk4Update_const_forcing, one_smul, exp_one_matrix_eq_smul, Matrix.mulVec_zero, smul_zero,
    add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, rk4Step_const, smul_zero, add_zero]
  intro heq
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hent := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hent
  have hgt : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
  linarith

end Witnesses

end NumericalAnalysis
