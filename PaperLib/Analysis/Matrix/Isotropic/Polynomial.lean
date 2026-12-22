module

public import PaperLib.Analysis.Polynomial.MultivariateBernstein
public import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Calculus.ContDiff.Star

/-!
# Multivariate Bernstein $C^1$ Box Approximation and $S_n$-Equivariant Polynomials

Domain-agnostic polynomial and approximation infrastructure for $S_n$-equivariant maps on
$\mathbb{R}^n$ and isotropic polynomial maps on real symmetric matrices:

1. **Multivariate Bernstein $C^1$ box approximation**: closed boxes `Matrix.boxIcc`,
   tensor-product Bernstein approximants `Matrix.mvBernsteinBox` and their polynomial lifts
   `Matrix.mvBernsteinBoxPoly`, preservation of $S_n$-equivariance
   (`Matrix.rename_mvBernsteinBoxPoly`, `Matrix.mvBernsteinBox_perm_equivariant`), and uniform
   $C^1$ convergence on compact boxes (`Matrix.tendstoUniformlyOn_mvBernsteinBox_of_continuousOn`,
   `Matrix.tendstoUniformlyOn_mvBernsteinBox`, `Matrix.tendstoUniformlyOn_fderiv_mvBernsteinBox`).
2. **$S_n$-equivariant polynomials and matrix smoothness**: algebraic decomposition of any
   $S_n$-equivariant tuple of polynomials in terms of elementary symmetric polynomials and powers
   `(X i) ^ k` for `k < n` (`Matrix.exists_coeff_esymm_of_permEquivariant`), and $C^\infty$
   smoothness of the resulting matrix polynomials on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`
   (`Matrix.contDiff_eval_esymm_matrixPow`, `Matrix.contDiff_eval_esymm_selfAdjointPow`,
   `Matrix.contDiff_eval_esymm_matrixPow_frobenius`).
3. **Concrete `Fin 2` witnesses**: verification of `Matrix.mvBernsteinBoxPoly`,
   `Matrix.exists_coeff_esymm_of_permEquivariant`, and `Matrix.contDiff_eval_esymm_matrixPow`
   on `p i = (∑ j, X j) * X i`.

## Main declarations

- `Matrix.boxIcc`, `Matrix.boxIcc_def`, `Matrix.mem_boxIcc`, `Matrix.isCompact_boxIcc`,
  `Matrix.convex_boxIcc`.
- `Matrix.mvBernsteinBox`, `Matrix.mvBernsteinBox_def`, `Matrix.mvBernsteinBoxPoly`,
  `Matrix.mvBernsteinBoxPoly_def`, `Matrix.eval_mvBernsteinBoxPoly`,
  `Matrix.rename_mvBernsteinBoxPoly`, `Matrix.mvBernsteinBox_perm_equivariant`,
  `Matrix.contDiff_mvBernsteinBox`.
- `Matrix.tendstoUniformlyOn_mvBernsteinBox_of_continuousOn`,
  `Matrix.tendstoUniformlyOn_mvBernsteinBox`,
  `Matrix.tendstoUniformlyOn_fderiv_mvBernsteinBox`.
- `Matrix.exists_coeff_esymm_of_permEquivariant`.
- `Matrix.contDiff_eval_esymm_matrixPow`, `Matrix.contDiff_eval_esymm_selfAdjointPow`,
  `Matrix.contDiff_eval_esymm_matrixPow_frobenius`.
- `Matrix.fin_two_equivariant_witness`.

## Source correspondence

Developed as reusable matrix-analysis infrastructure supporting $C^1$ isotropic matrix function
approximation via $S_n$-equivariant polynomials on spectral boxes and the fundamental theorem of
$S_n$-equivariant polynomials.

## References

* Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel
  Ghiba, et al., *A constitutive condition for idealized isotropic Cauchy elasticity involving
  the logarithmic strain*, arXiv:2409.01811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Matrix

/-! ### Section 1: Multivariate Bernstein $C^1$ Box Approximation and $S_n$-Equivariance -/

section BoxBernstein

/-- The closed hypercube `[a, b]^n` in `Fin n → ℝ`. -/
def boxIcc (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc a b

/-- Definitional unfolding of `Matrix.boxIcc`. -/
theorem boxIcc_def (n : ℕ) (a b : ℝ) :
    boxIcc n a b = Set.pi Set.univ fun _ ↦ Set.Icc a b := rfl

/-- Membership characterization for `Matrix.boxIcc`. -/
@[simp, grind =]
theorem mem_boxIcc {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ boxIcc n a b ↔ ∀ j, x j ∈ Set.Icc a b := by
  simp only [boxIcc_def, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- The closed box `Matrix.boxIcc n a b` is compact. -/
theorem isCompact_boxIcc (n : ℕ) (a b : ℝ) : IsCompact (boxIcc n a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed box `Matrix.boxIcc n a b` is convex. -/
theorem convex_boxIcc (n : ℕ) (a b : ℝ) : Convex ℝ (boxIcc n a b) :=
  convex_pi fun _ _ ↦ convex_Icc a b

private def boxGridPt (n m : ℕ) (a b : ℝ) (k : Fin n → Fin (m + 1)) (j : Fin n) : ℝ :=
  a + ((k j : ℝ) / (m : ℝ)) * (b - a)

private lemma boxGridPt_mem_boxIcc {n m : ℕ} (a b : ℝ) (hab : a ≤ b)
    (k : Fin n → Fin (m + 1)) : boxGridPt n m a b k ∈ boxIcc n a b := by
  rw [mem_boxIcc]; intro j; dsimp only [boxGridPt]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hratio0 : 0 ≤ (k j : ℝ) / (m : ℝ) := by positivity
  have hratio1 : (k j : ℝ) / (m : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (k j).isLt)) (by positivity)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hratio0 hba),
    by linarith [mul_le_of_le_one_left hba hratio1]⟩

/-- Tensor-product multivariate Bernstein approximation of `f : (Fin n → ℝ) → (Fin n → ℝ)`
of coordinate degree `m` on the closed box `[a, b]^n`. -/
def mvBernsteinBox (n m : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n → Fin (m + 1),
    f (fun j ↦ a + ((k j : ℝ) / (m : ℝ)) * (b - a)) i *
      Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k (fun j ↦ (x j - a) / (b - a))

/-- Definitional unfolding of `Matrix.mvBernsteinBox`. -/
theorem mvBernsteinBox_def (n m : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) :
    mvBernsteinBox n m a b f x i = ∑ k : Fin n → Fin (m + 1),
      f (fun j ↦ a + ((k j : ℝ) / (m : ℝ)) * (b - a)) i *
        Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k (fun j ↦ (x j - a) / (b - a)) :=
  rfl

/-- Multivariate polynomial realizing the `i`-th coordinate of `Matrix.mvBernsteinBox`. -/
def mvBernsteinBoxPoly (n m : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ ∑ k : Fin n → Fin (m + 1),
    MvPolynomial.C (f (fun j ↦ a + ((k j : ℝ) / (m : ℝ)) * (b - a)) i) *
      ∏ j : Fin n, MvPolynomial.C (m.choose (k j) : ℝ) *
        (MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X j - MvPolynomial.C a)) ^ (k j : ℕ) *
        (1 - MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X j - MvPolynomial.C a)) ^ (m - (k j : ℕ))

/-- Definitional unfolding of `Matrix.mvBernsteinBoxPoly`. -/
theorem mvBernsteinBoxPoly_def (n m : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin n) :
    mvBernsteinBoxPoly n m a b f i = ∑ k : Fin n → Fin (m + 1),
      MvPolynomial.C (f (fun j ↦ a + ((k j : ℝ) / (m : ℝ)) * (b - a)) i) *
        ∏ j : Fin n, MvPolynomial.C (m.choose (k j) : ℝ) *
          (MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X j - MvPolynomial.C a)) ^ (k j : ℕ) *
          (1 - MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X j - MvPolynomial.C a)) ^
            (m - (k j : ℕ)) :=
  rfl

/-- Evaluating `Matrix.mvBernsteinBoxPoly` at `x` recovers `Matrix.mvBernsteinBox`. -/
@[simp, grind =]
theorem eval_mvBernsteinBoxPoly (n m : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval x (mvBernsteinBoxPoly n m a b f i) = mvBernsteinBox n m a b f x i := by
  rw [mvBernsteinBoxPoly_def, mvBernsteinBox_def]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, map_one,
    MvPolynomial.eval_X, Polynomial.mvBernsteinBasis_def]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg _
    (Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_inv_mul])

/-- If `f` is $S_n$-equivariant on the closed box `[a, b]^n` (with `a ≤ b`), then
`Matrix.mvBernsteinBoxPoly` is $S_n$-equivariant under `MvPolynomial.rename`. -/
theorem rename_mvBernsteinBoxPoly {n m : ℕ} {a b : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hab : a ≤ b)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
      (∀ j, x j ∈ Set.Icc a b) → f (x ∘ σ) = f x ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    MvPolynomial.rename σ (mvBernsteinBoxPoly n m a b f i) =
      mvBernsteinBoxPoly n m a b f (σ i) := by
  rw [mvBernsteinBoxPoly_def, mvBernsteinBoxPoly_def, map_sum]
  let e : (Fin n → Fin (m + 1)) ≃ (Fin n → Fin (m + 1)) :=
    { toFun := fun k ↦ k ∘ σ.symm, invFun := fun k ↦ k ∘ σ,
      left_inv := fun k ↦ by ext j; simp, right_inv := fun k ↦ by ext j; simp }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  simp only [map_mul, MvPolynomial.rename_C, map_prod, map_pow, map_sub, map_one,
    MvPolynomial.rename_X]
  have hprod :
      ∏ j : Fin n, MvPolynomial.C (m.choose (k j) : ℝ) *
          (MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X (σ j) - MvPolynomial.C a)) ^ (k j : ℕ) *
          (1 - MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X (σ j) - MvPolynomial.C a)) ^
            (m - (k j : ℕ)) =
        ∏ j' : Fin n, MvPolynomial.C (m.choose (e k j') : ℝ) *
          (MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X j' - MvPolynomial.C a)) ^ (e k j' : ℕ) *
          (1 - MvPolynomial.C (b - a)⁻¹ * (MvPolynomial.X j' - MvPolynomial.C a)) ^
            (m - (e k j' : ℕ)) :=
    Fintype.prod_equiv σ _ _ fun j ↦ by simp [e]
  have hgrid :
      (fun j ↦ a + ((k j : ℝ) / (m : ℝ)) * (b - a)) = boxGridPt n m a b (e k) ∘ σ := by
    ext j; simp [boxGridPt, e]
  have heq_coeff : f (fun j ↦ a + ((k j : ℝ) / (m : ℝ)) * (b - a)) i =
      f (fun j ↦ a + ((e k j : ℝ) / (m : ℝ)) * (b - a)) (σ i) := by
    rw [hgrid, hf σ _ (mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab (e k)))]; rfl
  rw [hprod, heq_coeff]

/-- Pointwise $S_n$-equivariance of `Matrix.mvBernsteinBox` on all of `Fin n → ℝ`. -/
theorem mvBernsteinBox_perm_equivariant {n m : ℕ} {a b : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hab : a ≤ b)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
      (∀ j, x j ∈ Set.Icc a b) → f (x ∘ σ) = f x ∘ σ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    mvBernsteinBox n m a b f (x ∘ σ) = mvBernsteinBox n m a b f x ∘ σ := by
  ext i
  rw [← eval_mvBernsteinBoxPoly, ← MvPolynomial.eval_rename,
    rename_mvBernsteinBoxPoly hab hf σ i, eval_mvBernsteinBoxPoly]
  rfl

private lemma contDiff_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
      simpa only [map_mul, MvPolynomial.eval_X] using
        hp.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)

/-- `Matrix.mvBernsteinBox n m a b f` is $C^\infty$ smooth on `Fin n → ℝ`. -/
theorem contDiff_mvBernsteinBox (n m : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    ContDiff ℝ ⊤ (mvBernsteinBox n m a b f) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hfun : (fun x : Fin n → ℝ ↦ mvBernsteinBox n m a b f x i) =
      fun x ↦ MvPolynomial.eval x (mvBernsteinBoxPoly n m a b f i) :=
    funext fun x ↦ (eval_mvBernsteinBoxPoly n m a b f x i).symm
  rw [hfun]; exact contDiff_mvPolynomial_eval _

private def bern1 (m k : ℕ) (t : ℝ) : ℝ :=
  (m.choose k : ℝ) * t ^ k * (1 - t) ^ (m - k)

private lemma bern1_eq_eval (m k : ℕ) (t : ℝ) :
    bern1 m k t = (bernsteinPolynomial ℝ m k).eval t := by
  simp [bern1, bernsteinPolynomial]

private lemma bern1_nonneg {m k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ bern1 m k t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  unfold bern1; positivity

private lemma sum_bern1 (m : ℕ) (t : ℝ) : ∑ k : Fin (m + 1), bern1 m k t = 1 := by
  simp_rw [bern1_eq_eval,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (bernsteinPolynomial ℝ m k).eval t),
    ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]

private lemma variance_bern1 {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ∑ k : Fin (m + 1), ((k : ℝ) / (m : ℝ) - t) ^ 2 * bern1 m k t = t * (1 - t) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvar := congrArg (Polynomial.eval t) (bernsteinPolynomial.variance ℝ m)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_one] at hvar
  have hsum : ∑ k : Fin (m + 1), ((k : ℝ) / (m : ℝ) - t) ^ 2 * bern1 m k t =
      (∑ x ∈ Finset.range (m + 1),
        ((m : ℝ) * t - (x : ℝ)) ^ 2 * (bernsteinPolynomial ℝ m x).eval t) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) / (m : ℝ) - t) ^ 2 * bern1 m k t)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [bern1_eq_eval]; field_simp [hm0]; ring
  rw [hsum, hvar]; field_simp [hm0]

private lemma hasDerivAt_bern1_sum {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ k : Fin (m + 1), c k * bern1 m k s)
      ((m : ℝ) * ∑ k : Fin m, (c k.succ - c k.castSucc) * bern1 (m - 1) k t) t := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  let P : Polynomial ℝ := ∑ k : Fin (m' + 2), Polynomial.C (c k) * bernsteinPolynomial ℝ (m' + 1) k
  have hfun : (fun s ↦ ∑ k : Fin (m' + 2), c k * bern1 (m' + 1) k s) = fun s ↦ P.eval s :=
    funext fun s ↦ by simp [P, bern1_eq_eval, Polynomial.eval_finsetSum]
  rw [hfun]
  have hderiv : P.derivative.eval t =
      ((m' + 1 : ℕ) : ℝ) * ∑ k : Fin (m' + 1), (c k.succ - c k.castSucc) * bern1 m' k t := by
    have hP : P.derivative = ∑ k : Fin (m' + 2),
        Polynomial.C (c k) * (bernsteinPolynomial ℝ (m' + 1) k).derivative := by
      simp [P]
    rw [hP, Fin.sum_univ_succ]
    simp only [Fin.val_zero, bernsteinPolynomial.derivative_zero]
    have hrest : ∑ k : Fin (m' + 1),
        Polynomial.C (c k.succ) * (bernsteinPolynomial ℝ (m' + 1) (k.succ : ℕ)).derivative =
      ((m' + 1 : ℕ) : Polynomial ℝ) *
        (∑ k : Fin (m' + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m' k -
         ∑ k : Fin (m' + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m' (k + 1)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Fin.val_succ, bernsteinPolynomial.derivative_succ]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    have hshift :
        ∑ k : Fin (m' + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m' (k + 1) =
        ∑ k : Fin (m' + 1), Polynomial.C (c k.castSucc) * bernsteinPolynomial ℝ m' k -
          Polynomial.C (c 0) * bernsteinPolynomial ℝ m' 0 := by
      rw [Fin.sum_univ_castSucc]
      conv_lhs =>
        rhs; rhs
        rw [show bernsteinPolynomial ℝ m' ((Fin.last m' : Fin (m' + 1)) + 1) = 0 from by
          rw [Fin.val_last]; exact bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m')]
      rw [mul_zero, add_zero, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.castSucc_zero]
      have heq : ∑ k : Fin m', Polynomial.C (c k.castSucc.succ) * bernsteinPolynomial ℝ m' (k + 1) =
          ∑ k : Fin m', Polynomial.C (c k.succ.castSucc) * bernsteinPolynomial ℝ m' (k + 1) := rfl
      rw [heq]; ring
    have hcomb :
        Polynomial.C (c 0) * (-((m' + 1 : ℕ) : Polynomial ℝ) * bernsteinPolynomial ℝ m' 0) +
          ((m' + 1 : ℕ) : Polynomial ℝ) *
            (∑ k : Fin (m' + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m' k -
              (∑ k : Fin (m' + 1), Polynomial.C (c k.castSucc) * bernsteinPolynomial ℝ m' k -
                Polynomial.C (c 0) * bernsteinPolynomial ℝ m' 0)) =
        ((m' + 1 : ℕ) : Polynomial ℝ) * ∑ k : Fin (m' + 1),
          (Polynomial.C (c k.succ) - Polynomial.C (c k.castSucc)) * bernsteinPolynomial ℝ m' k := by
      simp only [Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]; push_cast; ring
    simp only [Nat.add_sub_cancel]
    rw [hrest, hshift, hcomb]
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum,
      Polynomial.eval_sub, Polynomial.eval_C, bern1_eq_eval]
  rw [← hderiv]; exact P.hasDerivAt t

private lemma prod_bern1_var_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    (ζ : ι → ℝ) (hζ : ∀ u, 0 ≤ ζ u ∧ ζ u ≤ 1) (u : ι) :
    ∑ k : ι → Fin (m + 1), (∏ v : ι, bern1 m (k v) (ζ v)) * ((k u : ℝ) / (m : ℝ) - ζ u) ^ 2 ≤
      1 / (m : ℝ) := by
  let h : ι → Fin (m + 1) → ℝ := fun v t ↦
    if v = u then ((t : ℝ) / (m : ℝ) - ζ v) ^ 2 * bern1 m t (ζ v) else bern1 m t (ζ v)
  have hprod : ∀ k : ι → Fin (m + 1),
      (∏ v : ι, bern1 m (k v) (ζ v)) * ((k u : ℝ) / (m : ℝ) - ζ u) ^ 2 = ∏ v : ι, h v (k v) :=
    fun k ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase Finset.univ (fun v ↦ h v (k v)) (Finset.mem_univ u)]
      have hrest : ∏ v ∈ Finset.univ.erase u, h v (k v) =
          ∏ v ∈ Finset.univ.erase u, bern1 m (k v) (ζ v) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [h, (Finset.mem_erase.mp hv).1]
      rw [hrest]; simp [h]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum h, Finset.prod_eq_single_of_mem u (Finset.mem_univ u)
    fun v _ hvu ↦ by simp [h, hvu, sum_bern1]]
  simp only [h, ↓reduceIte, variance_bern1 hm (ζ u)]
  have hζ1 : ζ u * (1 - ζ u) ≤ 1 := by have := (hζ u).1; have := (hζ u).2; nlinarith
  exact div_le_div_of_nonneg_right hζ1 (Nat.cast_nonneg m)

private lemma nat_div_atTop_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, C / (m : ℝ) < ε := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε (show 0 < C + 1 by positivity))
  refine eventually_atTop.mpr ⟨M + 1, fun m hm ↦ ?_⟩
  have h1 : (1 : ℝ) / (m : ℝ) < ε / (C + 1) :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)).trans_lt hM
  calc C / (m : ℝ) ≤ (C + 1) * (1 / (m : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma one_le_sum_sq_div {ι : Type*} [Fintype ι] (d : ι → ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ¬ ∀ i, |d i| < δ₀) : (1 : ℝ) ≤ ∑ i : ι, (d i) ^ 2 / δ₀ ^ 2 := by
  push Not at h; obtain ⟨i₀, hi₀⟩ := h
  have hsq : 1 ≤ (d i₀) ^ 2 / δ₀ ^ 2 := by
    rw [one_le_div (pow_pos hδ₀ 2)]; nlinarith [abs_nonneg (d i₀), sq_abs (d i₀)]
  exact hsq.trans (Finset.single_le_sum
    (f := fun i : ι ↦ (d i) ^ 2 / δ₀ ^ 2)
    (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))

private lemma compact_box_oscillation {n : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F]
    {g : (Fin n → ℝ) → F} (hg : ContinuousOn g (boxIcc n a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 0,
      (∀ x ∈ boxIcc n a b, ∀ y ∈ boxIcc n a b, dist y x < δ → ‖g y - g x‖ ≤ ε / 2) ∧
      (∀ x ∈ boxIcc n a b, ∀ y ∈ boxIcc n a b, ‖g y - g x‖ ≤ C) := by
  have huc : UniformContinuousOn g (boxIcc n a b) :=
    (isCompact_boxIcc n a b).uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ boxIcc n a b, ‖g y‖ ≤ M := by
    rcases (boxIcc n a b).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun y hy ↦ by simp [hemp] at hy⟩
    · obtain ⟨y₀, _, hy₀⟩ := (isCompact_boxIcc n a b).exists_isMaxOn hne
        (continuous_norm.comp_continuousOn hg)
      exact ⟨max 0 ‖g y₀‖, le_max_left _ _, fun y hy ↦ (hy₀ hy).trans (le_max_right _ _)⟩
  obtain ⟨M, hM0, hM⟩ := hbound
  exact ⟨δ, hδ_pos, 2 * M, by positivity,
    fun x hx y hy hdist ↦ (dist_eq_norm (g y) (g x) ▸ hδ y hy x hx hdist).le,
    fun x hx y hy ↦ (norm_sub_le _ _).trans (by linarith [hM y hy, hM x hx])⟩

private lemma bernstein_avg_sub_norm_lt {n : ℕ} {a b : ℝ} {α F : Type*} [Fintype α]
    [NormedAddCommGroup F] {g : (Fin n → ℝ) → F} {z : α → Fin n → ℝ} {w : α → ℝ} {x : Fin n → ℝ}
    {δ ε C : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∑ p : α, w p = 1)
    (hz : ∀ p, z p ∈ boxIcc n a b)
    (huc : ∀ y ∈ boxIcc n a b, dist y x < δ → ‖g y - g x‖ ≤ ε / 2)
    (hbound : ∀ y ∈ boxIcc n a b, ‖g y - g x‖ ≤ C)
    {B : α → ℝ} (hB0 : ∀ p, 0 ≤ B p) (hsplit : ∀ p, dist (z p) x < δ ∨ 1 ≤ B p)
    (hBsum : C * ∑ p : α, w p * B p < ε / 2) :
    ∑ p : α, w p * ‖g (z p) - g x‖ < ε := by
  classical
  let S : Finset α := Finset.univ.filter fun p ↦ dist (z p) x < δ
  have hS : ∑ p ∈ S, w p * ‖g (z p) - g x‖ ≤ ε / 2 := calc
    ∑ p ∈ S, w p * ‖g (z p) - g x‖ ≤ ∑ p ∈ S, w p * (ε / 2) :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
          (huc (z p) (hz p) (Finset.mem_filter.mp hp).2) (hw0 p)
    _ = (ε / 2) * ∑ p ∈ S, w p := by rw [mul_comm, Finset.sum_mul]
    _ ≤ (ε / 2) * ∑ p : α, w p := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun p _ _ ↦ hw0 p)
        (by positivity)
    _ = ε / 2 := by rw [hw1, mul_one]
  have hSc : ∑ p ∈ Sᶜ, w p * ‖g (z p) - g x‖ < ε / 2 := calc
    ∑ p ∈ Sᶜ, w p * ‖g (z p) - g x‖ ≤ ∑ p ∈ Sᶜ, C * (w p * B p) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hp_not : ¬ dist (z p) x < δ := by simpa [S] using hp
          calc w p * ‖g (z p) - g x‖ ≤ w p * C :=
                mul_le_mul_of_nonneg_left (hbound (z p) (hz p)) (hw0 p)
            _ = C * (w p * 1) := by ring
            _ ≤ C * (w p * B p) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((hsplit p).resolve_left hp_not) (hw0 p)) hC
    _ ≤ ∑ p : α, C * (w p * B p) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun p _ _ ↦ mul_nonneg hC (mul_nonneg (hw0 p) (hB0 p))
    _ = C * ∑ p : α, w p * B p := (Finset.mul_sum _ _ _).symm
    _ < ε / 2 := hBsum
  calc ∑ p : α, w p * ‖g (z p) - g x‖
      = (∑ p ∈ S, w p * ‖g (z p) - g x‖) + ∑ p ∈ Sᶜ, w p * ‖g (z p) - g x‖ :=
        (S.sum_add_sum_compl _).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hS hSc
    _ = ε := add_halves ε

/-- Uniform $C^0$ convergence of `Matrix.mvBernsteinBox` on `[a, b]^n` for any function
continuous on `Matrix.boxIcc n a b` (`a < b`). -/
theorem tendstoUniformlyOn_mvBernsteinBox_of_continuousOn {n : ℕ} {a b : ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hab : a < b) (hf : ContinuousOn f (boxIcc n a b)) :
    TendstoUniformlyOn (fun m ↦ mvBernsteinBox n m a b f) f atTop (boxIcc n a b) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ, hδ_pos, C, hC0, huc, hbound⟩ := compact_box_oscillation hf hε
  let δ₀ : ℝ := δ / (b - a); have hδ₀ : 0 < δ₀ := div_pos hδ_pos hba
  have htail := nat_div_atTop_lt (C := C * (n : ℝ) / δ₀ ^ 2) (by positivity) (half_pos hε)
  filter_upwards [eventually_ge_atTop 1, htail] with m hm hmtail x hx
  have hm_pos : 0 < m := by omega
  let ζ : Fin n → ℝ := fun j ↦ (x j - a) / (b - a)
  have hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ 1 := fun j ↦
    ⟨div_nonneg (sub_nonneg.mpr (mem_boxIcc.mp hx j).1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right (mem_boxIcc.mp hx j).2 a)⟩
  have hdiff_eq : mvBernsteinBox n m a b f x - f x =
      ∑ k : Fin n → Fin (m + 1),
        Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ • (f (boxGridPt n m a b k) - f x) := by
    ext i; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mvBernsteinBox_def]
    have hfx : f x i = ∑ k : Fin n → Fin (m + 1),
        Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ * f x i := by
      rw [← Finset.sum_mul, Polynomial.sum_mvBernsteinBasis, one_mul]
    conv_lhs => rhs; rw [hfx]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by change f (boxGridPt n m a b k) i * _ - _ = _; ring
  rw [dist_comm, dist_eq_norm, hdiff_eq]
  let B : (Fin n → Fin (m + 1)) → ℝ :=
    fun k ↦ ∑ j : Fin n, ((k j : ℝ) / (m : ℝ) - ζ j) ^ 2 / δ₀ ^ 2
  have hle_sum : ‖∑ k, Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ •
        (f (boxGridPt n m a b k) - f x)‖ ≤
      ∑ k, Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ *
        ‖f (boxGridPt n m a b k) - f x‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Polynomial.mvBernsteinBasis_nonneg k hζ)])
  refine hle_sum.trans_lt (bernstein_avg_sub_norm_lt (B := B) hC0 hε
    (fun k ↦ Polynomial.mvBernsteinBasis_nonneg k hζ) (Polynomial.sum_mvBernsteinBasis _ ζ)
    (fun k ↦ boxGridPt_mem_boxIcc a b hab.le k) (fun y hy hdist ↦ huc x hx y hy hdist)
    (fun y hy ↦ hbound x hx y hy)
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ?_)
  · intro k
    by_cases hk : ∀ j : Fin n, |(k j : ℝ) / (m : ℝ) - ζ j| < δ₀
    · left; rw [dist_eq_norm]; refine (pi_norm_lt_iff hδ_pos).mpr fun j ↦ ?_
      have hsub : boxGridPt n m a b k j - x j = ((k j : ℝ) / (m : ℝ) - ζ j) * (b - a) := by
        simp only [boxGridPt, ζ]; field_simp [hba.ne']; ring
      rw [Real.norm_eq_abs, Pi.sub_apply, hsub, abs_mul, abs_of_pos hba]
      exact (lt_div_iff₀ hba).mp (hk j)
    · exact Or.inr (one_le_sum_sq_div (fun j ↦ (k j : ℝ) / (m : ℝ) - ζ j) hδ₀ hk)
  · have hsum_var : ∑ k, Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ * B k ≤
        (n : ℝ) / (δ₀ ^ 2 * (m : ℝ)) := by
      simp_rw [B, Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ j : Fin n, ∑ k : Fin n → Fin (m + 1),
              Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ *
                (((k j : ℝ) / (m : ℝ) - ζ j) ^ 2 / δ₀ ^ 2)
          = ∑ j : Fin n, (∑ k : Fin n → Fin (m + 1),
              (∏ v : Fin n, bern1 m (k v) (ζ v)) * ((k j : ℝ) / (m : ℝ) - ζ j) ^ 2) / δ₀ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by
                simp only [Polynomial.mvBernsteinBasis_def, bern1]; ring
        _ ≤ ∑ _j : Fin n, (1 / (m : ℝ)) / δ₀ ^ 2 := Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_right (prod_bern1_var_le hm_pos ζ hζ j) (sq_nonneg δ₀)
        _ = (n : ℝ) / (δ₀ ^ 2 * (m : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    calc C * ∑ k, Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k ζ * B k
        ≤ C * ((n : ℝ) / (δ₀ ^ 2 * (m : ℝ))) := mul_le_mul_of_nonneg_left hsum_var hC0
      _ = (C * (n : ℝ) / δ₀ ^ 2) / (m : ℝ) := by ring
      _ < ε / 2 := hmtail

/-- Uniform $C^0$ convergence of `Matrix.mvBernsteinBox` on `[a, b]^n` for a $C^1$ function on an
open set containing `Matrix.boxIcc n a b`. -/
theorem tendstoUniformlyOn_mvBernsteinBox {n : ℕ} {a b : ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    (hab : a < b) (hsub : boxIcc n a b ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    TendstoUniformlyOn (fun m ↦ mvBernsteinBox n m a b f) f atTop (boxIcc n a b) :=
  tendstoUniformlyOn_mvBernsteinBox_of_continuousOn hab (hf.continuousOn.mono hsub)

private lemma hasDerivAt_update_self {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) s := by
  have hfun : Function.update x j = fun t ↦ x + (t - x j) • Pi.single j (1 : ℝ) := by
    ext t r; by_cases hr : r = j <;> simp [hr]
  rw [hfun]
  simpa using (((hasDerivAt_id s).sub_const (x j)).smul_const (Pi.single j (1 : ℝ))).const_add x

private lemma partial_deriv_mvBernsteinBox {n m : ℕ} (hm : 1 ≤ m) (a b : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    let ζ : Fin n → ℝ := fun r ↦ (x r - a) / (b - a)
    let split := Equiv.funSplitAt j (Fin (m + 1))
    fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) i =
      ((m : ℝ) / (b - a)) *
        ∑ k' : {u : Fin n // u ≠ j} → Fin (m + 1),
          (∏ u : {u : Fin n // u ≠ j}, bern1 m (k' u) (ζ u.val)) *
            ∑ r : Fin m,
              (f (boxGridPt n m a b (split.symm (r.succ, k'))) i -
               f (boxGridPt n m a b (split.symm (r.castSucc, k'))) i) *
                bern1 (m - 1) r (ζ j) := by
  intro ζ split
  have hdiff : DifferentiableAt ℝ (mvBernsteinBox n m a b f) x :=
    ((contDiff_mvBernsteinBox n m a b f).differentiable (by simp)).differentiableAt
  have hdiff' : HasFDerivAt (mvBernsteinBox n m a b f)
      (fderiv ℝ (mvBernsteinBox n m a b f) x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hdiff.hasFDerivAt
  have hchain : HasDerivAt (fun s ↦ mvBernsteinBox n m a b f (Function.update x j s) i)
      (fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) i) (x j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      (x j) (hdiff'.comp_hasDerivAt (x j) (hasDerivAt_update_self x j (x j)))
  let P_rest (k' : {u : Fin n // u ≠ j} → Fin (m + 1)) : ℝ :=
    ∏ u : {u : Fin n // u ≠ j}, bern1 m (k' u) (ζ u.val)
  let c (k' : {u : Fin n // u ≠ j} → Fin (m + 1)) (r : Fin (m + 1)) : ℝ :=
    f (boxGridPt n m a b (split.symm (r, k'))) i
  have hrew : (fun s : ℝ ↦ mvBernsteinBox n m a b f (Function.update x j s) i) =
      fun s ↦ ∑ k' : {u : Fin n // u ≠ j} → Fin (m + 1),
        P_rest k' * ∑ r : Fin (m + 1), c k' r * bern1 m r ((s - a) / (b - a)) := by
    ext s; rw [mvBernsteinBox_def]
    have hstep1 :
        ∑ k : Fin n → Fin (m + 1),
            f (fun u ↦ a + ((k u : ℝ) / (m : ℝ)) * (b - a)) i *
              Polynomial.mvBernsteinBasis (fun _ : Fin n ↦ m) k
                (fun u ↦ (Function.update x j s u - a) / (b - a)) =
          ∑ k : Fin n → Fin (m + 1), f (boxGridPt n m a b k) i *
            (P_rest (split k).2 * bern1 m (split k).1 ((s - a) / (b - a))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change f (boxGridPt n m a b k) i * _ = _; congr 1
      rw [Polynomial.mvBernsteinBasis_def]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · have herase : ∀ u ∈ Finset.univ.erase j,
            (m.choose (k u) : ℝ) * ((Function.update x j s u - a) / (b - a)) ^ (k u : ℕ) *
              (1 - (Function.update x j s u - a) / (b - a)) ^ (m - (k u : ℕ)) =
              bern1 m (k u) (ζ u) := fun u hu ↦ by
          simp [bern1, ζ, Function.update_of_ne (Finset.mem_erase.mp hu).1]
        rw [Finset.prod_congr rfl herase]
        exact Finset.prod_subtype (Finset.univ.erase j) (p := fun u ↦ u ≠ j)
          (fun _ ↦ by simp) (fun u ↦ bern1 m (k u) (ζ u))
      · simp [bern1, split]
    rw [hstep1, Fintype.sum_equiv split _ (fun p : Fin (m + 1) × ({u : Fin n // u ≠ j} →
        Fin (m + 1)) ↦
      c p.2 p.1 * (P_rest p.2 * bern1 m p.1 ((s - a) / (b - a)))) (fun k ↦ by
        simp only [c, split.symm_apply_apply]),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have h1d : ∀ k', HasDerivAt (fun s ↦ ∑ r : Fin (m + 1), c k' r * bern1 m r ((s - a) / (b - a)))
      (((m : ℝ) * ∑ r : Fin m, (c k' r.succ - c k' r.castSucc) * bern1 (m - 1) r (ζ j)) *
        (b - a)⁻¹) (x j) := fun k' ↦ by
    have hcomp := (hasDerivAt_bern1_sum hm (c k') (ζ j)).comp (x j)
      (((hasDerivAt_id (x j)).sub_const a).div_const (b - a))
    change HasDerivAt (fun s ↦ ∑ r : Fin (m + 1), c k' r * bern1 m r ((s - a) / (b - a))) _ (x j)
      at hcomp
    exact hcomp.congr_deriv (by simp only [one_div])
  have htotal : HasDerivAt (fun s ↦ mvBernsteinBox n m a b f (Function.update x j s) i)
      (∑ k' : {u : Fin n // u ≠ j} → Fin (m + 1),
        P_rest k' * (((m : ℝ) * ∑ r : Fin m,
          (c k' r.succ - c k' r.castSucc) * bern1 (m - 1) r (ζ j)) * (b - a)⁻¹)) (x j) := by
    rw [hrew]; exact HasDerivAt.fun_sum fun k' _ ↦ (h1d k').const_mul (P_rest k')
  rw [hchain.unique htotal, div_eq_mul_inv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ ↦ by dsimp only [P_rest, c]; ring

private lemma boxGridPt_mvt {n m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc n a b ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (j : Fin n) (k' : {u : Fin n // u ≠ j} → Fin (m + 1)) (r : Fin m) (i : Fin n) :
    let split := Equiv.funSplitAt j (Fin (m + 1))
    let y₀ := boxGridPt n m a b (split.symm (r.castSucc, k'))
    let y₁ := boxGridPt n m a b (split.symm (r.succ, k'))
    ∃ ξ ∈ Set.Ioo (y₀ j) (y₁ j),
      ((m : ℝ) / (b - a)) * (f y₁ i - f y₀ i) =
        fderiv ℝ f (Function.update y₀ j ξ) (Pi.single j 1) i := by
  intro split y₀ y₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hy0_j : y₀ j = a + ((r : ℝ) / (m : ℝ)) * (b - a) := by simp [y₀, boxGridPt, split]
  have hy1_j : y₁ j = a + (((r : ℝ) + 1) / (m : ℝ)) * (b - a) := by simp [y₁, boxGridPt, split]
  have hy_lt : y₀ j < y₁ j := by
    rw [hy0_j, hy1_j]
    linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (lt_add_one (r : ℝ)) hm_pos) hba]
  have hy_diff : y₁ j - y₀ j = (b - a) / (m : ℝ) := by
    rw [hy0_j, hy1_j]; field_simp [hm_pos.ne']; ring
  have hy1_eq : y₁ = Function.update y₀ j (y₁ j) := by
    ext u; by_cases hu : u = j
    · rw [hu, Function.update_self]
    · simp [y₀, y₁, boxGridPt, split, hu]
  have hy_seg : ∀ s ∈ Set.Icc (y₀ j) (y₁ j), Function.update y₀ j s ∈ boxIcc n a b := by
    intro s hs; rw [mem_boxIcc]; intro u
    by_cases hu : u = j
    · have h0 := mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab.le (split.symm (r.castSucc, k'))) j
      have h1 := mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab.le (split.symm (r.succ, k'))) j
      rw [hu, Function.update_self]; exact ⟨h0.1.trans hs.1, hs.2.trans h1.2⟩
    · rw [Function.update_of_ne hu]
      exact mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab.le (split.symm (r.castSucc, k'))) u
  let φ : ℝ → ℝ := fun s ↦ f (Function.update y₀ j s) i
  have hφ_deriv : ∀ s ∈ Set.Icc (y₀ j) (y₁ j),
      HasDerivAt φ (fderiv ℝ f (Function.update y₀ j s) (Pi.single j 1) i) s := fun s hs ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (((hf.differentiableOn (by simp) _ (hsub (hy_seg s hs))).differentiableAt
        (hU.mem_nhds (hsub (hy_seg s hs)))).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_update_self y₀ j s))
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s ↦ fderiv ℝ f (Function.update y₀ j s) (Pi.single j 1) i) hy_lt
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hφ_deriv s (Set.Ioo_subset_Icc_self hs))
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [hξ_slope]; dsimp only [φ]; rw [← hy1_eq, Function.update_eq_self, hy_diff]
  field_simp [hm_pos.ne', hba.ne']

private lemma partial_weights_var_bound {n m : ℕ} (hm : 2 ≤ m) (j : Fin n) (ζ : Fin n → ℝ)
    (hζ : ∀ u, 0 ≤ ζ u ∧ ζ u ≤ 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let w : ({u : Fin n // u ≠ j} → Fin (m + 1)) × Fin m → ℝ :=
      fun p ↦ (∏ u : {u : Fin n // u ≠ j}, bern1 m (p.1 u) (ζ u.val)) * bern1 (m - 1) p.2 (ζ j)
    let B : ({u : Fin n // u ≠ j} → Fin (m + 1)) × Fin m → ℝ := fun p ↦
      (∑ u : {u : Fin n // u ≠ j}, ((p.1 u : ℝ) / (m : ℝ) - ζ u.val) ^ 2 / δ₀ ^ 2) +
        ((p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 / (δ₀ / 2) ^ 2
    ∑ p, w p = 1 ∧
      ∑ p, w p * B p ≤ (n : ℝ) / (δ₀ ^ 2 * (m : ℝ)) + (4 / δ₀ ^ 2) / ((m - 1 : ℕ) : ℝ) := by
  intro w B
  have hm1 : 1 ≤ m := by omega
  have hw_sum_r : ∀ k', ∑ r : Fin m, w (k', r) =
      ∏ u : {u : Fin n // u ≠ j}, bern1 m (k' u) (ζ u.val) := fun k' ↦ by
    simp only [w, ← Finset.mul_sum]
    have hsm : ∑ r : Fin m, bern1 (m - 1) r (ζ j) = 1 := by
      rw [← sum_bern1 (m - 1) (ζ j)]
      exact (Fintype.sum_equiv (Fin.castOrderIso (Nat.sub_add_cancel hm1)).toEquiv _
        (fun r : Fin m ↦ bern1 (m - 1) r (ζ j)) fun _ ↦ rfl).symm
    rw [hsm, mul_one]
  have hw_sum_k' : ∑ k' : {u : Fin n // u ≠ j} → Fin (m + 1),
      (∏ u : {u : Fin n // u ≠ j}, bern1 m (k' u) (ζ u.val)) = 1 := by
    rw [← Fintype.prod_sum
      (fun (u : {u : Fin n // u ≠ j}) (t : Fin (m + 1)) ↦ bern1 m t (ζ u.val))]
    exact Finset.prod_eq_one fun u _ ↦ sum_bern1 m (ζ u.val)
  have hw_sum : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [hw_sum_r, hw_sum_k']
  refine ⟨hw_sum, ?_⟩
  have hsum_rest :
      ∑ p, w p * (∑ u : {u : Fin n // u ≠ j}, ((p.1 u : ℝ) / (m : ℝ) - ζ u.val) ^ 2 / δ₀ ^ 2) ≤
        (n : ℝ) / (δ₀ ^ 2 * (m : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ k', ∑ r : Fin m, w (k', r) *
          (∑ u : {u : Fin n // u ≠ j}, ((k' u : ℝ) / (m : ℝ) - ζ u.val) ^ 2 / δ₀ ^ 2) =
        (∏ v : {u : Fin n // u ≠ j}, bern1 m (k' v) (ζ v.val)) *
          (∑ u : {u : Fin n // u ≠ j}, ((k' u : ℝ) / (m : ℝ) - ζ u.val) ^ 2 / δ₀ ^ 2) :=
      fun k' ↦ by rw [← Finset.sum_mul, hw_sum_r]
    simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (m : ℝ)) / δ₀ ^ 2) fun u _ ↦ ?_).trans ?_
    · rw [show (∑ k' : {u : Fin n // u ≠ j} → Fin (m + 1),
            (∏ v : {u : Fin n // u ≠ j}, bern1 m (k' v) (ζ v.val)) *
              (((k' u : ℝ) / (m : ℝ) - ζ u.val) ^ 2 / δ₀ ^ 2)) =
          (∑ k' : {u : Fin n // u ≠ j} → Fin (m + 1),
            (∏ v : {u : Fin n // u ≠ j}, bern1 m (k' v) (ζ v.val)) *
              ((k' u : ℝ) / (m : ℝ) - ζ u.val) ^ 2) / δ₀ ^ 2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k' _ ↦ by ring]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg δ₀)
      exact prod_bern1_var_le (m := m) (by omega) (fun v : {u : Fin n // u ≠ j} ↦ ζ v.val)
        (fun v ↦ hζ v.val) u
    · simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      calc (Fintype.card {u : Fin n // u ≠ j} : ℝ) * ((1 * (m : ℝ)⁻¹) * (δ₀ ^ 2)⁻¹)
          ≤ (n : ℝ) * ((1 * (m : ℝ)⁻¹) * (δ₀ ^ 2)⁻¹) := by
            gcongr
            exact Nat.cast_le.mpr
              ((Fintype.card_subtype_le (fun u : Fin n ↦ u ≠ j)).trans_eq (Fintype.card_fin n))
        _ = (n : ℝ) / (δ₀ ^ 2 * (m : ℝ)) := by ring
  have hsum_j :
      ∑ p, w p * (((p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 / (δ₀ / 2) ^ 2) ≤
        (4 / δ₀ ^ 2) / ((m - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have h2 : ∑ k', ∑ r : Fin m, w (k', r) *
          (((r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 / (δ₀ / 2) ^ 2) =
        (∑ r : Fin m, ((r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 *
          bern1 (m - 1) r (ζ j)) / (δ₀ / 2) ^ 2 := by
      simp_rw [w, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw_sum_k', one_mul,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2]
    have hvar_j : ∑ r : Fin m, ((r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 *
          bern1 (m - 1) r (ζ j) = ζ j * (1 - ζ j) / ((m - 1 : ℕ) : ℝ) := by
      rw [← variance_bern1 (by omega : 0 < m - 1) (ζ j)]
      exact (Fintype.sum_equiv (Fin.castOrderIso (Nat.sub_add_cancel hm1)).toEquiv _
        (fun r : Fin m ↦ ((r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 * bern1 (m - 1) r (ζ j))
        fun _ ↦ rfl).symm
    rw [hvar_j]
    have hζ1 : ζ j * (1 - ζ j) ≤ 1 := by have := (hζ j).1; have := (hζ j).2; nlinarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    calc (ζ j * (1 - ζ j) / ((m - 1 : ℕ) : ℝ)) / (δ₀ / 2) ^ 2
        ≤ (1 / ((m - 1 : ℕ) : ℝ)) / (δ₀ / 2) ^ 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hζ1 hm1_pos.le) (by positivity)
      _ = (4 / δ₀ ^ 2) / ((m - 1 : ℕ) : ℝ) := by ring
  simp_rw [B, mul_add, Finset.sum_add_distrib]
  exact add_le_add hsum_rest hsum_j

private lemma partial_z_dist_lt {n m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) (j : Fin n) {δ δ₀ : ℝ} (hδ_pos : 0 < δ) (hδ₀ : δ₀ = δ / (b - a))
    (hm_small : (2 : ℝ) / (m : ℝ) < δ₀ / 2)
    (k' : {u : Fin n // u ≠ j} → Fin (m + 1)) (r : Fin m) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo
      (boxGridPt n m a b ((Equiv.funSplitAt j (Fin (m + 1))).symm (r.castSucc, k')) j)
      (boxGridPt n m a b ((Equiv.funSplitAt j (Fin (m + 1))).symm (r.succ, k')) j))
    (hk' : ∀ u : {u : Fin n // u ≠ j}, |(k' u : ℝ) / (m : ℝ) - (x u.val - a) / (b - a)| < δ₀)
    (hr : |(r : ℝ) / ((m - 1 : ℕ) : ℝ) - (x j - a) / (b - a)| < δ₀ / 2) :
    dist (Function.update
      (boxGridPt n m a b ((Equiv.funSplitAt j (Fin (m + 1))).symm (r.castSucc, k'))) j ξ)
      x < δ := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hba : 0 < b - a := sub_pos.mpr hab
  let split := Equiv.funSplitAt j (Fin (m + 1))
  let ζ : Fin n → ℝ := fun u ↦ (x u - a) / (b - a)
  rw [dist_eq_norm]; refine (pi_norm_lt_iff hδ_pos).mpr fun u ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  by_cases hu : u = j
  · subst hu
    let y₀ := boxGridPt n m a b (split.symm (r.castSucc, k'))
    let y₁ := boxGridPt n m a b (split.symm (r.succ, k'))
    have hy0_u : y₀ u = a + ((r : ℝ) / (m : ℝ)) * (b - a) := by simp [y₀, boxGridPt, split]
    have hy1_u : y₁ u = a + (((r : ℝ) + 1) / (m : ℝ)) * (b - a) := by simp [y₁, boxGridPt, split]
    have hξ_bound : |ξ - y₀ u| ≤ (b - a) / (m : ℝ) := by
      have hy_diff : y₁ u - y₀ u = (b - a) / (m : ℝ) := by
        rw [hy0_u, hy1_u]; field_simp [hm_pos.ne']; ring
      rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le)]
      exact (sub_le_sub_right hξ.2.le _).trans_eq hy_diff
    have hrat : |(r : ℝ) / (m : ℝ) - (r : ℝ) / ((m - 1 : ℕ) : ℝ)| ≤ 1 / (m : ℝ) := by
      have hr_le : (r : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt r.isLt
      have hsub_r : (r : ℝ) / (m : ℝ) - (r : ℝ) / ((m - 1 : ℕ) : ℝ) =
          -((r : ℝ) / ((m - 1 : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
        rw [← hcast]; ring
      rw [hsub_r, neg_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hm1_pos).mpr hr_le)
    have hzu : Function.update y₀ u ξ u - x u = (ξ - y₀ u) +
        (((r : ℝ) / (m : ℝ) - (r : ℝ) / ((m - 1 : ℕ) : ℝ)) +
          ((r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ u)) * (b - a) := by
      have hx_eq : x u = a + ζ u * (b - a) := by simp only [ζ]; field_simp [hba.ne']; ring
      rw [Function.update_self, hx_eq, hy0_u]; ring
    calc |Function.update y₀ u ξ u - x u|
        ≤ |ξ - y₀ u| + |((r : ℝ) / (m : ℝ) - (r : ℝ) / ((m - 1 : ℕ) : ℝ)) +
            ((r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ u)| * (b - a) := by
          rw [hzu]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hba]
      _ ≤ (b - a) / (m : ℝ) +
            (1 / (m : ℝ) + |(r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ u|) * (b - a) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add hrat le_rfl)
      _ = (2 / (m : ℝ) + |(r : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ u|) * (b - a) := by ring
      _ < (δ₀ / 2 + δ₀ / 2) * (b - a) := by gcongr
      _ = δ := by simp only [add_halves, hδ₀]; field_simp [hba.ne']
  · have hsub : Function.update (boxGridPt n m a b (split.symm (r.castSucc, k'))) j ξ u - x u =
        ((k' ⟨u, hu⟩ : ℝ) / (m : ℝ) - ζ u) * (b - a) := by
      rw [Function.update_of_ne hu]
      simp only [boxGridPt, split, Equiv.funSplitAt_symm_apply, dite_eq_right hu, ζ]
      field_simp [hba.ne']; ring
    rw [hsub, abs_mul, abs_of_pos hba]
    exact (lt_div_iff₀ hba).mp (hδ₀ ▸ hk' ⟨u, hu⟩)

private lemma tendstoUniformlyOn_partial_mvBernsteinBox {n : ℕ} {a b : ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    (hab : a < b) (hU : IsOpen U) (hsub : boxIcc n a b ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (i j : Fin n) :
    TendstoUniformlyOn (fun m x ↦ fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) i)
      (fun x ↦ fderiv ℝ f x (Pi.single j 1) i) atTop (boxIcc n a b) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  let g : (Fin n → ℝ) → ℝ := fun z ↦ fderiv ℝ f z (Pi.single j 1) i
  have hg_cont : ContinuousOn g (boxIcc n a b) := by
    have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
    have hev : Continuous (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L (Pi.single j 1) i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1)).continuous
    exact (hev.comp_continuousOn hfd).mono hsub
  obtain ⟨δ, hδ_pos, C, hC0, huc, hbound⟩ := compact_box_oscillation hg_cont hε
  let δ₀ : ℝ := δ / (b - a); have hδ₀ : 0 < δ₀ := div_pos hδ_pos hba
  have hm_small := nat_div_atTop_lt (C := 2) zero_le_two (half_pos hδ₀)
  have htail1 := nat_div_atTop_lt (C := C * (n : ℝ) / δ₀ ^ 2) (by positivity)
    (by positivity : 0 < ε / 4)
  have htail2 : ∀ᶠ m : ℕ in atTop, C * (4 / δ₀ ^ 2) / ((m - 1 : ℕ) : ℝ) < ε / 4 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (nat_div_atTop_lt (C := C * (4 / δ₀ ^ 2)) (by positivity) (by positivity : 0 < ε / 4))
    exact eventually_atTop.mpr ⟨N + 1, fun m hm ↦ hN (m - 1) (by omega)⟩
  filter_upwards [eventually_ge_atTop 2, hm_small, htail1, htail2] with
      m hm hm_small' htail1' htail2' x hx
  have hm1 : 1 ≤ m := by omega
  let ζ : Fin n → ℝ := fun u ↦ (x u - a) / (b - a)
  have hζ : ∀ u, 0 ≤ ζ u ∧ ζ u ≤ 1 := fun u ↦
    ⟨div_nonneg (sub_nonneg.mpr (mem_boxIcc.mp hx u).1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right (mem_boxIcc.mp hx u).2 a)⟩
  let split := Equiv.funSplitAt j (Fin (m + 1))
  choose ξ hξ_mem hξ_eq using fun k' r ↦ boxGridPt_mvt hm1 hab hU hsub hf j k' r i
  let z : ({u : Fin n // u ≠ j} → Fin (m + 1)) × Fin m → Fin n → ℝ :=
    fun p ↦ Function.update (boxGridPt n m a b (split.symm (p.2.castSucc, p.1))) j (ξ p.1 p.2)
  have hz_mem : ∀ p, z p ∈ boxIcc n a b := fun p ↦ by
    rw [mem_boxIcc]; intro u
    by_cases hu : u = j
    · have h0 := mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab.le (split.symm (p.2.castSucc, p.1))) j
      have h1 := mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab.le (split.symm (p.2.succ, p.1))) j
      dsimp only [z]; rw [hu, Function.update_self]
      exact ⟨h0.1.trans (hξ_mem p.1 p.2).1.le, (hξ_mem p.1 p.2).2.le.trans h1.2⟩
    · simpa [z, Function.update_of_ne hu] using
        mem_boxIcc.mp (boxGridPt_mem_boxIcc a b hab.le (split.symm (p.2.castSucc, p.1))) u
  let w : ({u : Fin n // u ≠ j} → Fin (m + 1)) × Fin m → ℝ :=
    fun p ↦ (∏ u : {u : Fin n // u ≠ j}, bern1 m (p.1 u) (ζ u.val)) * bern1 (m - 1) p.2 (ζ j)
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p ↦
    mul_nonneg (Finset.prod_nonneg fun u _ ↦ bern1_nonneg (hζ u.val).1 (hζ u.val).2)
      (bern1_nonneg (hζ j).1 (hζ j).2)
  let B : ({u : Fin n // u ≠ j} → Fin (m + 1)) × Fin m → ℝ := fun p ↦
    (∑ u : {u : Fin n // u ≠ j}, ((p.1 u : ℝ) / (m : ℝ) - ζ u.val) ^ 2 / δ₀ ^ 2) +
      ((p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 / (δ₀ / 2) ^ 2
  have hB0 : ∀ p, 0 ≤ B p := fun p ↦
    add_nonneg (Finset.sum_nonneg fun u _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨hw_sum, hB_bound⟩ := partial_weights_var_bound hm j ζ hζ hδ₀
  have hpart : fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) i - g x =
      ∑ p, w p * (g (z p) - g x) := by
    rw [partial_deriv_mvBernsteinBox hm1 a b f x i j, Finset.mul_sum,
      Fintype.sum_prod_type (fun p ↦ w p * (g (z p) - g x))]
    have hlhs :
        ∑ k', ((m : ℝ) / (b - a)) * ((∏ u, bern1 m (k' u) (ζ u.val)) *
            ∑ r : Fin m, (f (boxGridPt n m a b (split.symm (r.succ, k'))) i -
              f (boxGridPt n m a b (split.symm (r.castSucc, k'))) i) * bern1 (m - 1) r (ζ j)) =
          ∑ k', ∑ r : Fin m, w (k', r) * g (z (k', r)) := by
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmv := hξ_eq k' r; dsimp only [w, g, z]; rw [← hmv]; ring
    rw [hlhs]
    have hgx : g x = ∑ k', ∑ r : Fin m, w (k', r) * g x := by
      rw [← Fintype.sum_prod_type (fun p ↦ w p * g x), ← Finset.sum_mul, hw_sum, one_mul]
    conv_lhs => rhs; rw [hgx]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [dist_comm, Real.dist_eq, hpart]
  have hle_sum : |∑ p, w p * (g (z p) - g x)| ≤ ∑ p, w p * ‖g (z p) - g x‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [abs_mul, abs_of_nonneg (hw_nonneg p), Real.norm_eq_abs])
  refine hle_sum.trans_lt (bernstein_avg_sub_norm_lt hC0 hε hw_nonneg hw_sum hz_mem
    (fun y hy hdist ↦ huc x hx y hy hdist) (fun y hy ↦ hbound x hx y hy) hB0 ?_ ?_)
  · intro p
    by_cases hp : (∀ u : {u : Fin n // u ≠ j}, |(p.1 u : ℝ) / (m : ℝ) - ζ u.val| < δ₀) ∧
        |(p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j| < δ₀ / 2
    · exact Or.inl (partial_z_dist_lt hm hab x j hδ_pos rfl hm_small' p.1 p.2 (hξ_mem p.1 p.2)
        hp.1 hp.2)
    · right; rw [not_and_or] at hp
      rcases hp with hrest | hj₀
      · exact (one_le_sum_sq_div (fun u ↦ (p.1 u : ℝ) / (m : ℝ) - ζ u.val) hδ₀ hrest).trans
          (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      · rw [not_lt] at hj₀
        have h1 : 1 ≤ ((p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j) ^ 2 / (δ₀ / 2) ^ 2 := by
          rw [one_le_div (pow_pos (half_pos hδ₀) 2)]
          nlinarith [abs_nonneg ((p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j),
            sq_abs ((p.2 : ℝ) / ((m - 1 : ℕ) : ℝ) - ζ j)]
        exact h1.trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun u _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)))
  · calc C * ∑ p, w p * B p
        ≤ C * ((n : ℝ) / (δ₀ ^ 2 * (m : ℝ)) + (4 / δ₀ ^ 2) / ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_bound hC0
      _ = C * (n : ℝ) / δ₀ ^ 2 / (m : ℝ) + C * (4 / δ₀ ^ 2) / ((m - 1 : ℕ) : ℝ) := by ring
      _ < ε / 4 + ε / 4 := add_lt_add htail1' htail2'
      _ = ε / 2 := by ring

/-- Uniform $C^1$ derivative convergence of `Matrix.mvBernsteinBox` on `[a, b]^n` for any
function `f` that is $C^1$ on an open set containing `Matrix.boxIcc n a b`. -/
theorem tendstoUniformlyOn_fderiv_mvBernsteinBox {n : ℕ} {a b : ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    (hab : a < b) (hU : IsOpen U) (hsub : boxIcc n a b ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    TendstoUniformlyOn (fun m x ↦ fderiv ℝ (mvBernsteinBox n m a b f) x)
      (fderiv ℝ f) atTop (boxIcc n a b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Metric.tendstoUniformlyOn_iff]
    refine fun ε hε ↦ Filter.Eventually.of_forall fun m x _ ↦ ?_
    rw [Subsingleton.elim (fderiv ℝ (mvBernsteinBox 0 m a b f) x) (fderiv ℝ f x), dist_self]
    exact hε
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let ε' : ℝ := ε / (2 * (n : ℝ)); have hε' : 0 < ε' := by positivity
    have hcoord : ∀ p : Fin n × Fin n, ∀ᶠ m : ℕ in atTop, ∀ x ∈ boxIcc n a b,
        dist (fderiv ℝ f x (Pi.single p.2 1) p.1)
          (fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single p.2 1) p.1) < ε' := fun p ↦
      Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_partial_mvBernsteinBox hab hU hsub hf p.1 p.2) ε' hε'
    refine (Filter.eventually_all.mpr hcoord).mono fun m hm x hx ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have hbound : ‖fderiv ℝ (mvBernsteinBox n m a b f) x - fderiv ℝ f x‖ ≤ (n : ℝ) * ε' := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv_eq : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hdiff_v : (fderiv ℝ (mvBernsteinBox n m a b f) x - fderiv ℝ f x) v =
          ∑ j : Fin n, v j •
            (fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) -
              fderiv ℝ f x (Pi.single j 1)) := by
        conv_lhs => rw [hv_eq]
        simp only [map_sum, map_smul, sub_apply]
      rw [hdiff_v]
      have hcoord_j : ∀ j : Fin n,
          ‖fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) -
            fderiv ℝ f x (Pi.single j 1)‖ ≤ ε' := fun j ↦
        (pi_norm_le_iff_of_nonneg hε'.le).mpr fun i ↦ by
          have hmi := hm (i, j) x hx
          rw [dist_comm, Real.dist_eq] at hmi
          exact hmi.le
      calc ‖∑ j : Fin n, v j •
              (fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) -
                fderiv ℝ f x (Pi.single j 1))‖
          ≤ ∑ j : Fin n, ‖v j‖ *
              ‖fderiv ℝ (mvBernsteinBox n m a b f) x (Pi.single j 1) -
                fderiv ℝ f x (Pi.single j 1)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_smul _ _).le)
        _ ≤ ∑ _j : Fin n, ‖v‖ * ε' := Finset.sum_le_sum fun j _ ↦
            mul_le_mul (norm_le_pi_norm v j) (hcoord_j j) (norm_nonneg _) (norm_nonneg _)
        _ = (n : ℝ) * ε' * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc ‖fderiv ℝ (mvBernsteinBox n m a b f) x - fderiv ℝ f x‖
        ≤ (n : ℝ) * ε' := hbound
      _ = ε / 2 := by simp only [ε']; field_simp [hn_pos.ne']
      _ < ε := half_lt_self hε

end BoxBernstein

/-! ### Section 2: Fundamental Theorem of $S_n$-Equivariant Polynomials -/

section EquivariantPolynomials

private def liftPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 fun j ↦ (τ j).succ
  invFun := Fin.cases 0 fun j ↦ (τ.symm j).succ
  left_inv := Fin.cases rfl fun j ↦ by simp
  right_inv := Fin.cases rfl fun j ↦ by simp

private lemma liftPerm_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) : liftPerm τ 0 = 0 := rfl

private lemma finSuccEquiv_rename_liftPerm {m : ℕ} {R : Type*} [CommRing R]
    (τ : Equiv.Perm (Fin m)) (q : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.finSuccEquiv R m (MvPolynomial.rename (liftPerm τ) q) =
      Polynomial.map (MvPolynomial.rename τ).toRingHom (MvPolynomial.finSuccEquiv R m q) := by
  suffices h : (MvPolynomial.finSuccEquiv R m).toRingHom.comp
      (MvPolynomial.rename (R := R) (liftPerm τ)).toRingHom =
      (Polynomial.mapRingHom (MvPolynomial.rename (R := R) τ).toRingHom).comp
        (MvPolynomial.finSuccEquiv R m).toRingHom from
    DFunLike.congr_fun h q
  refine MvPolynomial.ringHom_ext (fun r ↦ by
    simp [MvPolynomial.algebraMap_eq, MvPolynomial.finSuccEquiv_apply]) ?_
  exact Fin.cases (by simp [liftPerm_zero, MvPolynomial.finSuccEquiv_X_zero])
    fun j ↦ by simp [liftPerm, MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_symm_C {m : ℕ} {R : Type*} [CommRing R]
    (c : MvPolynomial (Fin m) R) :
    (MvPolynomial.finSuccEquiv R m).symm (Polynomial.C c) =
      MvPolynomial.rename Fin.succ c := by
  apply (MvPolynomial.finSuccEquiv R m).injective
  rw [AlgEquiv.apply_symm_apply]
  induction c using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_symm_X {m : ℕ} {R : Type*} [CommRing R] :
    (MvPolynomial.finSuccEquiv R m).symm Polynomial.X = MvPolynomial.X (0 : Fin (m + 1)) := by
  apply (MvPolynomial.finSuccEquiv R m).injective; simp [MvPolynomial.finSuccEquiv_X_zero]

private lemma esymm_finSucc_identity {m : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : k < m) :
    MvPolynomial.esymm (Fin (m + 1)) R (k + 1) =
      MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R (k + 1)) +
        MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R k) := by
  have hL := MvPolynomial.prod_C_add_X_eq_sum_esymm R (Fin (m + 1))
  have hR := congrArg (Polynomial.mapRingHom (MvPolynomial.rename (R := R) Fin.succ).toRingHom)
    (MvPolynomial.prod_C_add_X_eq_sum_esymm R (Fin m))
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_prod, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
    MvPolynomial.rename_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Fintype.card_fin] at hL hR
  have hsplit : ∑ j ∈ Finset.range (m + 2),
      Polynomial.C (MvPolynomial.esymm (Fin (m + 1)) R j) * Polynomial.X ^ (m + 1 - j) =
      (Polynomial.X + Polynomial.C (MvPolynomial.X 0)) * ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R j)) *
          Polynomial.X ^ (m - j) := by
    rw [← hL, Fin.prod_univ_succ, hR]
  have hcoeff := congrArg (fun P : Polynomial (MvPolynomial (Fin (m + 1)) R) ↦ P.coeff (m - k))
    hsplit
  have hcL : (∑ j ∈ Finset.range (m + 2),
      Polynomial.C (MvPolynomial.esymm (Fin (m + 1)) R j) * Polynomial.X ^ (m + 1 - j)).coeff
        (m - k) = MvPolynomial.esymm (Fin (m + 1)) R (k + 1) := by
    rw [Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_single_of_mem (k + 1) ?_ fun j hj hne ↦ ?_).trans ?_
    · rw [Finset.mem_range]; omega
    · have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; intro; omega
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff]; intro; omega
  have hcR1 : (Polynomial.X * ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R j)) *
        Polynomial.X ^ (m - j)).coeff (m - k) =
      MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R (k + 1)) := by
    rw [show m - k = (m - (k + 1)) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_single_of_mem (k + 1) ?_ fun j hj hne ↦ ?_).trans ?_
    · rw [Finset.mem_range]; omega
    · have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; intro; omega
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff]; intro; omega
  have hcR2 : (Polynomial.C (MvPolynomial.X 0) * ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R j)) *
        Polynomial.X ^ (m - j)).coeff (m - k) =
      MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R k) := by
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]; congr 1
    refine (Finset.sum_eq_single_of_mem k ?_ fun j hj hne ↦ ?_).trans ?_
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
    · have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; intro; omega
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff]; intro h; exact absurd rfl h
  rw [hcL, add_mul, Polynomial.coeff_add, hcR1, hcR2] at hcoeff
  exact hcoeff

private lemma x_zero_pow_succ_eq_sum_esymm (m : ℕ) (R : Type*) [CommRing R] :
    (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) ^ (m + 1) =
      ∑ r : Fin (m + 1),
        (-1) ^ (r : ℕ) * MvPolynomial.esymm (Fin (m + 1)) R (r + 1) *
          (MvPolynomial.X (0 : Fin (m + 1))) ^ (m - (r : ℕ)) := by
  have hvieta := congrArg (Polynomial.eval (-MvPolynomial.X (0 : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) R)) (MvPolynomial.prod_C_add_X_eq_sum_esymm R (Fin (m + 1)))
  have hprod0 : (∏ i : Fin (m + 1), (Polynomial.X + Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin (m + 1)) R))).eval (-MvPolynomial.X 0) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp)
  rw [hprod0, Polynomial.eval_finsetSum, Finset.sum_range_succ'] at hvieta
  simp only [Fintype.card_fin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.sub_zero, MvPolynomial.esymm_zero, one_mul] at hvieta
  have hmul : (-1 : MvPolynomial (Fin (m + 1)) R) ^ (m + 1) *
      ((∑ x ∈ Finset.range (m + 1), MvPolynomial.esymm (Fin (m + 1)) R (x + 1) *
        (-MvPolynomial.X 0) ^ (m + 1 - (x + 1))) + (-MvPolynomial.X 0) ^ (m + 1)) = 0 := by
    rw [← hvieta, mul_zero]
  rw [mul_add, Finset.mul_sum] at hmul
  have hlead : (-1 : MvPolynomial (Fin (m + 1)) R) ^ (m + 1) *
      (-MvPolynomial.X (0 : Fin (m + 1))) ^ (m + 1) = (MvPolynomial.X 0) ^ (m + 1) := by
    rw [← mul_pow]; simp
  have htail :
      ∑ x ∈ Finset.range (m + 1), (-1 : MvPolynomial (Fin (m + 1)) R) ^ (m + 1) *
        (MvPolynomial.esymm (Fin (m + 1)) R (x + 1) * (-MvPolynomial.X 0) ^ (m + 1 - (x + 1))) =
      -∑ r : Fin (m + 1), (-1) ^ (r : ℕ) * MvPolynomial.esymm (Fin (m + 1)) R (r + 1) *
        (MvPolynomial.X 0) ^ (m - (r : ℕ)) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow_neg : (-MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R) ^
        (m + 1 - (r + 1)) = (-1) ^ (m - (r : ℕ)) * (MvPolynomial.X 0) ^ (m - (r : ℕ)) := by
      rw [Nat.add_sub_add_right, neg_eq_neg_one_mul, mul_pow]
    have hsgn : (-1 : MvPolynomial (Fin (m + 1)) R) ^ (m + 1) * (-1) ^ (m - (r : ℕ)) =
        -(-1) ^ (r : ℕ) := by
      rw [← pow_add, show m + 1 + (m - (r : ℕ)) = 2 * (m - (r : ℕ)) + ((r : ℕ) + 1) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]
      ring
    rw [hpow_neg]
    calc (-1 : MvPolynomial (Fin (m + 1)) R) ^ (m + 1) *
            (MvPolynomial.esymm (Fin (m + 1)) R (r + 1) *
              ((-1) ^ (m - (r : ℕ)) * (MvPolynomial.X 0) ^ (m - (r : ℕ))))
        = ((-1) ^ (m + 1) * (-1) ^ (m - (r : ℕ))) *
            MvPolynomial.esymm (Fin (m + 1)) R (r + 1) * (MvPolynomial.X 0) ^ (m - (r : ℕ)) := by
          ring
      _ = -((-1) ^ (r : ℕ) * MvPolynomial.esymm (Fin (m + 1)) R (r + 1) *
            (MvPolynomial.X 0) ^ (m - (r : ℕ))) := by
          rw [hsgn]; ring
  rw [hlead, htail, neg_add_eq_zero] at hmul
  exact hmul.symm

private def esymmSpanMem (m : ℕ) (R : Type*) [CommRing R] (f : MvPolynomial (Fin (m + 1)) R) :
    Prop :=
  ∃ q : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R, f = ∑ k : Fin (m + 1),
    MvPolynomial.aeval (fun r : Fin (m + 1) ↦ MvPolynomial.esymm (Fin (m + 1)) R (r + 1)) (q k) *
      (MvPolynomial.X 0) ^ (k : ℕ)

private lemma esymmSpanMem_aeval {m : ℕ} {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin (m + 1)) R) :
    esymmSpanMem m R (MvPolynomial.aeval
      (fun r : Fin (m + 1) ↦ MvPolynomial.esymm (Fin (m + 1)) R (r + 1)) g) := by
  refine ⟨fun k ↦ if k = 0 then g else 0, ?_⟩
  rw [Fin.sum_univ_succ]; simp

private lemma esymmSpanMem_add {m : ℕ} {R : Type*} [CommRing R]
    {f g : MvPolynomial (Fin (m + 1)) R}
    (hf : esymmSpanMem m R f) (hg : esymmSpanMem m R g) : esymmSpanMem m R (f + g) := by
  obtain ⟨qf, rfl⟩ := hf; obtain ⟨qg, rfl⟩ := hg
  exact ⟨fun k ↦ qf k + qg k, by simp only [map_add, add_mul, Finset.sum_add_distrib]⟩

private lemma esymmSpanMem_mul_aeval {m : ℕ} {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin (m + 1)) R) {f : MvPolynomial (Fin (m + 1)) R}
    (hf : esymmSpanMem m R f) :
    esymmSpanMem m R (MvPolynomial.aeval
      (fun r : Fin (m + 1) ↦ MvPolynomial.esymm (Fin (m + 1)) R (r + 1)) g * f) := by
  obtain ⟨qf, rfl⟩ := hf
  refine ⟨fun k ↦ g * qf k, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_mul, mul_assoc]

private lemma esymmSpanMem_mul_X_zero {m : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin (m + 1)) R} (hf : esymmSpanMem m R f) :
    esymmSpanMem m R (MvPolynomial.X 0 * f) := by
  obtain ⟨q, rfl⟩ := hf
  let E : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
    fun r ↦ MvPolynomial.esymm (Fin (m + 1)) R (r + 1)
  have hmul :
      MvPolynomial.X (0 : Fin (m + 1)) * ∑ k : Fin (m + 1), MvPolynomial.aeval E (q k) *
          (MvPolynomial.X 0) ^ (k : ℕ) =
        (∑ k : Fin m, MvPolynomial.aeval E (q k.castSucc) * (MvPolynomial.X 0) ^ (k.succ : ℕ)) +
          MvPolynomial.aeval E (q (Fin.last m)) * (MvPolynomial.X 0) ^ (m + 1) := by
    rw [Finset.mul_sum, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]; ring
    · simp only [Fin.val_last, pow_succ]; ring
  have h1 : esymmSpanMem m R
      (∑ k : Fin m, MvPolynomial.aeval E (q k.castSucc) * (MvPolynomial.X 0) ^ (k.succ : ℕ)) :=
    ⟨Fin.cases 0 (fun k ↦ q k.castSucc), by rw [Fin.sum_univ_succ]; simp [E]⟩
  have h2 : esymmSpanMem m R
      (MvPolynomial.aeval E (q (Fin.last m)) * (MvPolynomial.X 0) ^ (m + 1)) := by
    rw [x_zero_pow_succ_eq_sum_esymm m R, Finset.mul_sum]
    refine Finset.sum_induction _ (fun g ↦ esymmSpanMem m R g)
      (fun _ _ ha hb ↦ esymmSpanMem_add ha hb) ⟨0, by simp⟩ fun r _ ↦ ?_
    have hcoef : MvPolynomial.aeval E (q (Fin.last m)) *
          ((-1) ^ (r : ℕ) * MvPolynomial.esymm (Fin (m + 1)) R (r + 1) *
            (MvPolynomial.X 0) ^ (m - (r : ℕ))) =
        MvPolynomial.aeval E (q (Fin.last m) * ((-1) ^ (r : ℕ) * MvPolynomial.X r)) *
          (MvPolynomial.X 0) ^ (m - (r : ℕ)) := by
      simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, E]; ring
    rw [hcoef]
    let k₀ : Fin (m + 1) := ⟨m - (r : ℕ), by omega⟩
    refine ⟨fun k ↦ if k = k₀ then q (Fin.last m) * ((-1) ^ (r : ℕ) * MvPolynomial.X r) else 0, ?_⟩
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
    simp [k₀, E]
  rw [hmul]; exact esymmSpanMem_add h1 h2

private lemma esymmSpanMem_mul {m : ℕ} {R : Type*} [CommRing R]
    {f g : MvPolynomial (Fin (m + 1)) R}
    (hf : esymmSpanMem m R f) (hg : esymmSpanMem m R g) : esymmSpanMem m R (f * g) := by
  obtain ⟨qf, rfl⟩ := hf
  rw [Finset.sum_mul]
  refine Finset.sum_induction _ (fun h ↦ esymmSpanMem m R h)
    (fun _ _ ha hb ↦ esymmSpanMem_add ha hb) ⟨0, by simp⟩ fun k _ ↦ ?_
  have hpow : ∀ (d : ℕ) (h : MvPolynomial (Fin (m + 1)) R),
      esymmSpanMem m R h → esymmSpanMem m R ((MvPolynomial.X 0) ^ d * h) := fun d ↦ by
    induction d with
    | zero => intro h hh; simpa using hh
    | succ d ih => intro h hh; rw [pow_succ', mul_assoc]; exact esymmSpanMem_mul_X_zero (ih h hh)
  rw [mul_assoc]; exact esymmSpanMem_mul_aeval (qf k) (hpow (k : ℕ) g hg)

private def esymmPowerSubalgebra (m : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (MvPolynomial (Fin (m + 1)) R) where
  carrier := {f | esymmSpanMem m R f}
  mul_mem' := esymmSpanMem_mul
  one_mem' := by simpa using esymmSpanMem_aeval (MvPolynomial.C (σ := Fin (m + 1)) (1 : R))
  add_mem' := esymmSpanMem_add
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' c := by simpa using esymmSpanMem_aeval (MvPolynomial.C (σ := Fin (m + 1)) c)

private lemma lift_esymm_mem_subalgebra (m : ℕ) (R : Type*) [CommRing R] :
    ∀ k : ℕ, k ≤ m → MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R k) ∈
      esymmPowerSubalgebra m R := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hkm
      have hk : k < m := hkm
      rw [eq_sub_of_add_eq (esymm_finSucc_identity (R := R) hk).symm]
      refine Subalgebra.sub_mem _ ?_ (esymmSpanMem_mul_X_zero (ih hk.le))
      have hes : MvPolynomial.esymm (Fin (m + 1)) R (k + 1) =
          MvPolynomial.aeval (fun r : Fin (m + 1) ↦ MvPolynomial.esymm (Fin (m + 1)) R (r + 1))
            (MvPolynomial.X (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (m + 1)) :
              MvPolynomial (Fin (m + 1)) R) := by simp
      rw [hes]; exact esymmSpanMem_aeval _

private lemma aeval_lift_esymm_mem_subalgebra (m : ℕ) (R : Type*) [CommRing R]
    (g : MvPolynomial (Fin m) R) :
    MvPolynomial.aeval
        (fun r : Fin m ↦ MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R (r + 1))) g ∈
      esymmPowerSubalgebra m R := by
  induction g using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
  | add g₁ g₂ hg₁ hg₂ => simp only [map_add]; exact Subalgebra.add_mem _ hg₁ hg₂
  | mul_X g₁ r hg₁ =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact Subalgebra.mul_mem _ hg₁ (lift_esymm_mem_subalgebra m R (r + 1) r.isLt)

/-- **Fundamental Theorem of $S_n$-Equivariant Polynomials**: any $S_n$-equivariant tuple
`p : Fin n → MvPolynomial (Fin n) R` admits coefficient polynomials
`q : Fin n → MvPolynomial (Fin n) R` in the elementary symmetric polynomials such that
`p i = ∑ k : Fin n, aeval (fun r ↦ esymm (Fin n) R (r + 1)) (q k) * (X i) ^ k`. -/
theorem exists_coeff_esymm_of_permEquivariant {n : ℕ} {R : Type*} [CommRing R]
    {p : Fin n → MvPolynomial (Fin n) R}
    (hp : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), MvPolynomial.rename σ (p i) = p (σ i)) :
    ∃ q : Fin n → MvPolynomial (Fin n) R, ∀ i : Fin n,
      p i = ∑ k : Fin n,
        (MvPolynomial.aeval (fun r : Fin n ↦ MvPolynomial.esymm (Fin n) R (r + 1)) (q k)) *
          (MvPolynomial.X i) ^ (k : ℕ) := by
  cases n with
  | zero => exact ⟨fun k ↦ k.elim0, fun i ↦ i.elim0⟩
  | succ m =>
      let F := MvPolynomial.finSuccEquiv R m (p 0)
      have hsym : ∀ d : ℕ, (F.coeff d).IsSymmetric := fun d τ ↦ by
        have hF : Polynomial.map (MvPolynomial.rename τ).toRingHom F = F := by
          rw [← finSuccEquiv_rename_liftPerm, hp (liftPerm τ) 0, liftPerm_zero]
        simpa [Polynomial.coeff_map] using congrArg (fun Q : Polynomial _ ↦ Q.coeff d) hF
      have hp0_mem : p 0 ∈ esymmPowerSubalgebra m R := by
        have hp0_sum : p 0 = ∑ d ∈ F.support,
            MvPolynomial.rename Fin.succ (F.coeff d) * (MvPolynomial.X (0 : Fin (m + 1))) ^ d := by
          conv_lhs =>
            rw [← (MvPolynomial.finSuccEquiv R m).symm_apply_apply (p 0),
              Polynomial.as_sum_support_C_mul_X_pow (MvPolynomial.finSuccEquiv R m (p 0))]
          rw [map_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by
            rw [map_mul, map_pow, finSuccEquiv_symm_C, finSuccEquiv_symm_X]
        rw [hp0_sum]
        refine Subalgebra.sum_mem _ fun d _ ↦ Subalgebra.mul_mem _ ?_ ?_
        · obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_fin_surjective R (m := m) (n := m) le_rfl
            ⟨F.coeff d, (MvPolynomial.mem_symmetricSubalgebra _).mpr (hsym d)⟩
          have hcd : F.coeff d =
              MvPolynomial.aeval (fun r : Fin m ↦ MvPolynomial.esymm (Fin m) R (r + 1)) g := by
            simpa [MvPolynomial.esymmAlgHom_apply] using congrArg Subtype.val hg.symm
          have haeval : MvPolynomial.rename Fin.succ (F.coeff d) = MvPolynomial.aeval
              (fun r : Fin m ↦ MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) R (r + 1)))
              g := by
            rw [hcd, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
          rw [haeval]; exact aeval_lift_esymm_mem_subalgebra m R g
        · have hx0 : MvPolynomial.X (0 : Fin (m + 1)) ∈ esymmPowerSubalgebra m R := by
            change esymmSpanMem m R (MvPolynomial.X 0)
            simpa using esymmSpanMem_mul_X_zero (esymmPowerSubalgebra m R).one_mem
          exact Subalgebra.pow_mem _ hx0 d
      obtain ⟨q, hq⟩ := hp0_mem
      refine ⟨q, fun i ↦ ?_⟩
      have hpi : p i = MvPolynomial.rename (Equiv.swap 0 i) (p 0) := by
        rw [hp (Equiv.swap 0 i) 0, Equiv.swap_apply_left]
      rw [hpi, hq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left,
        ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 1
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun r ↦ by
        simp [MvPolynomial.rename_esymm]) (q k)

end EquivariantPolynomials

/-! ### Section 3: Matrix Polynomial Smoothness on Self-Adjoint Matrices -/

section MatrixSmoothness

private def matrixToPiEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun A i j := A i j
  invFun f := Matrix.of f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma contDiff_eigenEsymm_of_entries {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ x, (A x).IsHermitian)
    (hA_cd : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ A x i j)) (r : Fin n) :
    ContDiff ℝ ⊤ (fun x ↦ Matrix.eigenEsymm (A x) (hA x) (r + 1)) := by
  have hfun : (fun x ↦ Matrix.eigenEsymm (A x) (hA x) (r + 1)) =
      fun x ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
        ((A x).submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det :=
    funext fun x ↦ Matrix.eigenEsymm_eq_sum_principal_minors (A x) (hA x) (Nat.succ_le_of_lt r.isLt)
  rw [hfun]
  refine ContDiff.sum fun s _ ↦ ?_
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const ?_
  exact contDiff_prod fun j _ ↦ hA_cd (σ j).val j.val

private lemma contDiff_mvPolynomial_eval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Type*} (P : MvPolynomial σ ℝ) {g : E → σ → ℝ} (hg : ∀ r, ContDiff ℝ ⊤ (fun x ↦ g x r)) :
    ContDiff ℝ ⊤ (fun x ↦ MvPolynomial.eval (g x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p r hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hg r)

section L2OperatorSmooth

open scoped Matrix.Norms.L2Operator

private lemma contDiff_selfAdjoint_entry (n : ℕ) (i j : Fin n) :
    ContDiff ℝ ⊤ (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ A.val i j) := by
  let e : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
    (matrixToPiEquiv n).toContinuousLinearEquiv
  exact (contDiff_apply_apply ℝ i j).comp
    (e.contDiff.comp (selfAdjoint.contDiff_subtype_val ℝ))

private def symmPartCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ⟨(1 / 2 : ℝ) • (X + Xᵀ), by
        rw [selfAdjoint.mem_iff, star_smul, star_trivial, star_add, star_eq_conjTranspose,
          star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
          conjTranspose_eq_transpose_of_trivial, transpose_transpose, add_comm]⟩
      map_add' := fun X Y ↦ by ext i j; simp [transpose_add]; ring
      map_smul' := fun r X ↦ by ext i j; simp [transpose_smul]; ring }

private lemma symmPartCLM_val (n : ℕ) (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    symmPartCLM n A.val = A := by
  ext i j
  have hsym : A.valᵀ = A.val :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr A.property)
  simp only [symmPartCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, hsym, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Smoothness of symmetric-matrix invariant polynomials**: for any tuple of coefficient
polynomials `q : Fin n → MvPolynomial (Fin n) ℝ`, the matrix-valued map
`A ↦ ∑ k : Fin n, MvPolynomial.eval (fun r ↦ eigenEsymm A.val _ (r + 1)) (q k) • A.val ^ k`
is `ContDiff ℝ ⊤` on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` under `Matrix.Norms.L2Operator`. -/
theorem contDiff_eval_esymm_matrixPow {n : ℕ} (q : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      ∑ k : Fin n,
        (MvPolynomial.eval
          (fun r : Fin n ↦
            Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
          (q k)) • (A.val ^ (k : ℕ))) :=
  ContDiff.sum fun k _ ↦
    (contDiff_mvPolynomial_eval_comp (q k)
      (contDiff_eigenEsymm_of_entries (fun A ↦ isHermitian_iff_isSelfAdjoint.mpr A.property)
        (contDiff_selfAdjoint_entry n))).smul ((selfAdjoint.contDiff_subtype_val ℝ).pow k)

/-- Smoothness of the same invariant matrix polynomial valued directly in
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` under `Matrix.Norms.L2Operator`. -/
theorem contDiff_eval_esymm_selfAdjointPow {n : ℕ} (q : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      ∑ k : Fin n,
        (MvPolynomial.eval
          (fun r : Fin n ↦
            Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
          (q k)) • (A ^ (k : ℕ))) := by
  let F : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    fun A ↦ ∑ k : Fin n,
      (MvPolynomial.eval
        (fun r : Fin n ↦
          Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
        (q k)) • (A ^ (k : ℕ))
  change ContDiff ℝ ⊤ F
  have hfun : F = symmPartCLM n ∘ fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      ∑ k : Fin n,
        (MvPolynomial.eval
          (fun r : Fin n ↦
            Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
          (q k)) • (A.val ^ (k : ℕ)) := by
    ext A i j
    have hcoe : (F A).val = ∑ k : Fin n,
        (MvPolynomial.eval
          (fun r : Fin n ↦
            Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
          (q k)) • (A.val ^ (k : ℕ)) := by
      simp [F]
    have hsym := congrArg (fun M : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ M.val i j)
      (symmPartCLM_val n (F A))
    rw [Function.comp_apply, ← hcoe]
    exact hsym.symm
  rw [hfun]
  exact (symmPartCLM n).contDiff.comp (contDiff_eval_esymm_matrixPow q)

end L2OperatorSmooth

section FrobeniusSmooth

open scoped Matrix.Norms.Frobenius

/-- Smoothness of symmetric-matrix invariant polynomials under `Matrix.Norms.Frobenius`. -/
theorem contDiff_eval_esymm_matrixPow_frobenius {n : ℕ} (q : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      ∑ k : Fin n,
        (MvPolynomial.eval
          (fun r : Fin n ↦
            Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
          (q k)) • (A.val ^ (k : ℕ))) := by
  let e : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
    (matrixToPiEquiv n).toContinuousLinearEquiv
  have hent : ∀ i j, ContDiff ℝ ⊤ (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ A.val i j) :=
    fun i j ↦ (contDiff_apply_apply ℝ i j).comp
      (e.contDiff.comp (selfAdjoint.contDiff_subtype_val ℝ))
  exact ContDiff.sum fun k _ ↦
    (contDiff_mvPolynomial_eval_comp (q k)
      (contDiff_eigenEsymm_of_entries (fun A ↦ isHermitian_iff_isSelfAdjoint.mpr A.property)
        hent)).smul ((selfAdjoint.contDiff_subtype_val ℝ).pow k)

end FrobeniusSmooth

end MatrixSmoothness

/-! ### Section 4: Concrete `Fin 2` Witness -/

section Witness

open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 2` non-vacuity witness verifying `Matrix.mvBernsteinBoxPoly`,
`Matrix.exists_coeff_esymm_of_permEquivariant`, and `Matrix.contDiff_eval_esymm_matrixPow` on
`p i = (∑ j, X j) * X i`. -/
theorem fin_two_equivariant_witness :
    let p : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      fun i ↦ (∑ j : Fin 2, MvPolynomial.X j) * MvPolynomial.X i
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ MvPolynomial.eval x (p i)
    (∀ (σ : Equiv.Perm (Fin 2)) (i : Fin 2), MvPolynomial.rename σ (p i) = p (σ i)) ∧
      (∀ (σ : Equiv.Perm (Fin 2)) (i : Fin 2),
        MvPolynomial.rename σ (mvBernsteinBoxPoly 2 2 0 1 f i) =
          mvBernsteinBoxPoly 2 2 0 1 f (σ i)) ∧
      mvBernsteinBox 2 2 0 1 f ![1, 0] 0 = 1 ∧
      mvBernsteinBox 2 2 0 1 f ![1, 0] 1 = 0 ∧
      (∃ q : Fin 2 → MvPolynomial (Fin 2) ℝ,
        (∀ i, p i = ∑ k : Fin 2,
          (MvPolynomial.aeval (fun r : Fin 2 ↦ MvPolynomial.esymm (Fin 2) ℝ (r + 1)) (q k)) *
            (MvPolynomial.X i) ^ (k : ℕ)) ∧
        ContDiff ℝ ⊤ (fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦
          ∑ k : Fin 2,
            (MvPolynomial.eval
              (fun r : Fin 2 ↦
                Matrix.eigenEsymm A.val (isHermitian_iff_isSelfAdjoint.mpr A.property) (r + 1))
              (q k)) • (A.val ^ (k : ℕ)))) := by
  intro p f
  have hp_eq : ∀ (σ : Equiv.Perm (Fin 2)) (i : Fin 2), MvPolynomial.rename σ (p i) = p (σ i) :=
    fun σ i ↦ by
      simp only [p, map_mul, map_sum, MvPolynomial.rename_X,
        Fintype.sum_equiv σ _ (fun j ↦ MvPolynomial.X j) fun _ ↦ rfl]
  have hf_eq : ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ),
      (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → f (x ∘ σ) = f x ∘ σ := fun σ x _ ↦ by
    ext i; simp only [f, Function.comp_apply, ← MvPolynomial.eval_rename, hp_eq σ i]
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := fun q i ↦ if i = 0 then q.1 else q.2
      left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl }
  have hbox0 : mvBernsteinBox 2 2 0 1 f ![1, 0] 0 = 1 := by
    rw [mvBernsteinBox_def, Fintype.sum_equiv e _ (fun q : Fin 3 × Fin 3 ↦
      f (fun j ↦ ((e.symm q j : ℝ) / 2)) 0 * Polynomial.mvBernsteinBasis (fun _ : Fin 2 ↦ 2)
        (e.symm q) (fun j ↦ ![1, 0] j)) (fun k ↦ by rw [e.symm_apply_apply]; norm_num)]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.prod_univ_two, Polynomial.mvBernsteinBasis_def,
      f, p, MvPolynomial.eval_mul, MvPolynomial.eval_X, Fin.sum_univ_two]
    norm_num [e]
  have hbox1 : mvBernsteinBox 2 2 0 1 f ![1, 0] 1 = 0 := by
    rw [mvBernsteinBox_def, Fintype.sum_equiv e _ (fun q : Fin 3 × Fin 3 ↦
      f (fun j ↦ ((e.symm q j : ℝ) / 2)) 1 * Polynomial.mvBernsteinBasis (fun _ : Fin 2 ↦ 2)
        (e.symm q) (fun j ↦ ![1, 0] j)) (fun k ↦ by rw [e.symm_apply_apply]; norm_num)]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.prod_univ_two, Polynomial.mvBernsteinBasis_def,
      f, p, MvPolynomial.eval_mul, MvPolynomial.eval_X, Fin.sum_univ_two]
    norm_num [e]
  obtain ⟨q, hq⟩ := exists_coeff_esymm_of_permEquivariant hp_eq
  exact ⟨hp_eq, rename_mvBernsteinBoxPoly zero_le_one hf_eq, hbox0, hbox1,
    q, hq, contDiff_eval_esymm_matrixPow q⟩

end Witness

end Matrix

end
