module

public import PaperLib.Analysis.FockSpace.OrthogonalBergman
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Holomorphic–Antiholomorphic Polynomials and Gaussian Wick Contractions

Develops the polynomial carrier `MvPolynomial (Complex.FockKernelVar n) ℂ` on `ℂ^n × ℂ^n`, its
evaluation map `Complex.evalFockPoly` with injectivity, coordinate/parity/projection endomorphisms,
the exact 1D Bargmann–Fock Gaussian Wick moment identity, and the multi-dimensional algebraic Wick
contraction bilinear operator `Complex.fockWickComp`.

## Main declarations

- `Complex.FockKernelVar`, `Complex.fockKernelVarEquiv`, `Complex.evalFockPoly`,
  `Complex.evalFockPoly_injective`, `Complex.evalFockPoly_eq_iff`
- `Complex.fockPolyReZ`, `Complex.fockPolyImZ`, `Complex.fockPolyReW`, `Complex.fockPolyImW`,
  `Complex.fockPolyNeg`, `Complex.fockPolySwap`, `Complex.fockPolyLift`,
  `Complex.fockPolyKillNormalLeft`, `Complex.fockPolyKillNormalRight`
- `Complex.integrable_pow_mul_conj_pow_exp_wick`, `Complex.integral_pow_mul_conj_pow_exp_wick`
- `Complex.wickPoly1D`, `Complex.evalFockPoly_wickPoly1D`, `Complex.fockWickComp`,
  `Complex.totalDegree_fockWickComp_le`, `Complex.integrable_and_integral_fockWickComp`,
  `Complex.fockPolyNeg_fockWickComp`, factor-moving rules, and `fockWickComp_one_*` contractions.

## References

* Siarhei Finski, *Semiclassical Ohsawa-Takegoshi extension theorem and asymptotics of the
  orthogonal Bergman kernel*, arXiv:2109.06851 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory MvPolynomial
open scoped Real ENNReal ComplexConjugate

namespace Complex

/-! ### 1. Holomorphic–Antiholomorphic Polynomial Carrier on `ℂ^n × ℂ^n` -/

/-- Variable index for complex polynomials on `(Fin n → ℂ) × (Fin n → ℂ)` in coordinates
`(z, conj z, w, conj w)`. -/
inductive FockKernelVar (n : ℕ) : Type
  | z (i : Fin n) | zBar (i : Fin n) | w (i : Fin n) | wBar (i : Fin n)
  deriving DecidableEq

/-- Explicit equivalence identifying `FockKernelVar n` with `(Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)`. -/
@[expose] def fockKernelVarEquiv (n : ℕ) :
    FockKernelVar n ≃ (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) where
  toFun | .z i => .inl (.inl i) | .zBar i => .inl (.inr i)
        | .w i => .inr (.inl i) | .wBar i => .inr (.inr i)
  invFun | .inl (.inl i) => .z i | .inl (.inr i) => .zBar i
         | .inr (.inl i) => .w i | .inr (.inr i) => .wBar i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (i | i) | (i | i) <;> rfl

/-- `Fintype` instance on `FockKernelVar n` of cardinality `4 * n`. -/
instance instFintypeFockKernelVar (n : ℕ) : Fintype (FockKernelVar n) :=
  Fintype.ofEquiv _ (fockKernelVarEquiv n).symm

/-- Evaluation of `P : MvPolynomial (FockKernelVar n) ℂ` at `(z, w) ∈ ℂ^n × ℂ^n`. -/
@[expose] def evalFockPoly {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval (fun v ↦ match v with
    | .z i => z i | .zBar i => conj (z i) | .w i => w i | .wBar i => conj (w i)) P

theorem evalFockPoly_def {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    evalFockPoly P z w = MvPolynomial.eval (fun v ↦ match v with
      | .z i => z i | .zBar i => conj (z i) | .w i => w i | .wBar i => conj (w i)) P := rfl

@[simp, grind =] theorem evalFockPoly_C {n : ℕ} (c : ℂ) (z w : Fin n → ℂ) :
    evalFockPoly (C c) z w = c := by rw [evalFockPoly_def, eval_C]

@[simp, grind =] theorem evalFockPoly_X_z {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (X (.z i)) z w = z i := by rw [evalFockPoly_def, eval_X]

@[simp, grind =] theorem evalFockPoly_X_zBar {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (X (.zBar i)) z w = conj (z i) := by rw [evalFockPoly_def, eval_X]

@[simp, grind =] theorem evalFockPoly_X_w {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (X (.w i)) z w = w i := by rw [evalFockPoly_def, eval_X]

@[simp, grind =] theorem evalFockPoly_X_wBar {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (X (.wBar i)) z w = conj (w i) := by rw [evalFockPoly_def, eval_X]

@[simp] theorem evalFockPoly_zero {n : ℕ} (z w : Fin n → ℂ) :
    evalFockPoly (0 : MvPolynomial (FockKernelVar n) ℂ) z w = 0 := map_zero _

@[simp] theorem evalFockPoly_one {n : ℕ} (z w : Fin n → ℂ) :
    evalFockPoly (1 : MvPolynomial (FockKernelVar n) ℂ) z w = 1 := map_one _

@[simp] theorem evalFockPoly_add {n : ℕ} (P Q : MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (P + Q) z w = evalFockPoly P z w + evalFockPoly Q z w := map_add _ P Q

@[simp] theorem evalFockPoly_sub {n : ℕ} (P Q : MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (P - Q) z w = evalFockPoly P z w - evalFockPoly Q z w := map_sub _ P Q

@[simp] theorem evalFockPoly_neg {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (-P) z w = -evalFockPoly P z w := map_neg _ P

@[simp] theorem evalFockPoly_mul {n : ℕ} (P Q : MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (P * Q) z w = evalFockPoly P z w * evalFockPoly Q z w := map_mul _ P Q

@[simp] theorem evalFockPoly_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (c • P) z w = c * evalFockPoly P z w := by
  rw [smul_eq_C_mul, evalFockPoly_mul, evalFockPoly_C]

@[simp] theorem evalFockPoly_pow {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ) (k : ℕ) (z w) :
    evalFockPoly (P ^ k) z w = evalFockPoly P z w ^ k := map_pow _ P k

@[simp] theorem evalFockPoly_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (∑ i ∈ s, f i) z w = ∑ i ∈ s, evalFockPoly (f i) z w := map_sum _ f s

@[simp] theorem evalFockPoly_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (FockKernelVar n) ℂ) (z w) :
    evalFockPoly (∏ i ∈ s, f i) z w = ∏ i ∈ s, evalFockPoly (f i) z w := map_prod _ f s

/-- Joint continuity of `(z, w) ↦ evalFockPoly P z w`. -/
@[fun_prop] theorem continuous_evalFockPoly {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ) :
    Continuous (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ evalFockPoly P p.1 p.2) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [evalFockPoly_C]; fun_prop
  | add _ _ hp hq => simp only [evalFockPoly_add]; exact hp.add hq
  | mul_X _ v hp =>
    simp only [evalFockPoly_mul]; refine hp.mul ?_
    cases v <;> simp only [evalFockPoly_X_z, evalFockPoly_X_zBar, evalFockPoly_X_w,
      evalFockPoly_X_wBar] <;> fun_prop

/-- Degree-1 polynomial representing the real part `(z i).re` on `ℂ^n × ℂ^n`. -/
@[expose] def fockPolyReZ {n : ℕ} (i : Fin n) : MvPolynomial (FockKernelVar n) ℂ :=
  C (2 : ℂ)⁻¹ * (X (.z i) + X (.zBar i))

/-- Degree-1 polynomial representing the imaginary part `(z i).im` on `ℂ^n × ℂ^n`. -/
@[expose] def fockPolyImZ {n : ℕ} (i : Fin n) : MvPolynomial (FockKernelVar n) ℂ :=
  C (-(I / 2)) * (X (.z i) - X (.zBar i))

/-- Degree-1 polynomial representing the real part `(w i).re` on `ℂ^n × ℂ^n`. -/
@[expose] def fockPolyReW {n : ℕ} (i : Fin n) : MvPolynomial (FockKernelVar n) ℂ :=
  C (2 : ℂ)⁻¹ * (X (.w i) + X (.wBar i))

/-- Degree-1 polynomial representing the imaginary part `(w i).im` on `ℂ^n × ℂ^n`. -/
@[expose] def fockPolyImW {n : ℕ} (i : Fin n) : MvPolynomial (FockKernelVar n) ℂ :=
  C (-(I / 2)) * (X (.w i) - X (.wBar i))

theorem fockPolyReZ_def {n : ℕ} (i : Fin n) :
    fockPolyReZ i = C (2 : ℂ)⁻¹ * (X (.z i) + X (.zBar i)) := rfl

theorem fockPolyImZ_def {n : ℕ} (i : Fin n) :
    fockPolyImZ i = C (-(I / 2)) * (X (.z i) - X (.zBar i)) := rfl

theorem fockPolyReW_def {n : ℕ} (i : Fin n) :
    fockPolyReW i = C (2 : ℂ)⁻¹ * (X (.w i) + X (.wBar i)) := rfl

theorem fockPolyImW_def {n : ℕ} (i : Fin n) :
    fockPolyImW i = C (-(I / 2)) * (X (.w i) - X (.wBar i)) := rfl

@[simp, grind =] theorem evalFockPoly_fockPolyReZ {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyReZ i) z w = ((z i).re : ℂ) := by
  rw [fockPolyReZ_def, evalFockPoly_mul, evalFockPoly_C, evalFockPoly_add, evalFockPoly_X_z,
    evalFockPoly_X_zBar, Complex.add_conj]; push_cast; ring

@[simp, grind =] theorem evalFockPoly_fockPolyImZ {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyImZ i) z w = ((z i).im : ℂ) := by
  rw [fockPolyImZ_def, evalFockPoly_mul, evalFockPoly_C, evalFockPoly_sub, evalFockPoly_X_z,
    evalFockPoly_X_zBar, Complex.sub_conj]
  have hI := Complex.I_sq; push_cast; linear_combination -(z i).im * hI

@[simp, grind =] theorem evalFockPoly_fockPolyReW {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyReW i) z w = ((w i).re : ℂ) := by
  rw [fockPolyReW_def, evalFockPoly_mul, evalFockPoly_C, evalFockPoly_add, evalFockPoly_X_w,
    evalFockPoly_X_wBar, Complex.add_conj]; push_cast; ring

@[simp, grind =] theorem evalFockPoly_fockPolyImW {n : ℕ} (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyImW i) z w = ((w i).im : ℂ) := by
  rw [fockPolyImW_def, evalFockPoly_mul, evalFockPoly_C, evalFockPoly_sub, evalFockPoly_X_w,
    evalFockPoly_X_wBar, Complex.sub_conj]
  have hI := Complex.I_sq; push_cast; linear_combination -(w i).im * hI

private lemma totalDegree_linear_pair_le {n : ℕ} (c : ℂ) (u v : FockKernelVar n) :
    (C c * (X u + X v)).totalDegree ≤ 1 ∧ (C c * (X u - X v)).totalDegree ≤ 1 := by
  have hneg : (-X v : MvPolynomial (FockKernelVar n) ℂ).totalDegree ≤ 1 := by
    rw [neg_eq_neg_one_mul, show (-1 : MvPolynomial (FockKernelVar n) ℂ) = C (-1) by simp]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])
  exact ⟨(totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]; exact (totalDegree_add _ _).trans (by simp [totalDegree_X]),
    (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add, sub_eq_add_neg]
      exact (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) hneg)⟩

/-- `fockPolyReZ i` has total degree at most `1`. -/
theorem totalDegree_fockPolyReZ_le {n : ℕ} (i : Fin n) : (fockPolyReZ i).totalDegree ≤ 1 :=
  (totalDegree_linear_pair_le _ _ _).1

/-- `fockPolyImZ i` has total degree at most `1`. -/
theorem totalDegree_fockPolyImZ_le {n : ℕ} (i : Fin n) : (fockPolyImZ i).totalDegree ≤ 1 :=
  (totalDegree_linear_pair_le _ _ _).2

/-- `fockPolyReW i` has total degree at most `1`. -/
theorem totalDegree_fockPolyReW_le {n : ℕ} (i : Fin n) : (fockPolyReW i).totalDegree ≤ 1 :=
  (totalDegree_linear_pair_le _ _ _).1

/-- `fockPolyImW i` has total degree at most `1`. -/
theorem totalDegree_fockPolyImW_le {n : ℕ} (i : Fin n) : (fockPolyImW i).totalDegree ≤ 1 :=
  (totalDegree_linear_pair_le _ _ _).2

/-- Sign-negation `ℂ`-algebra endomorphism `X v ↦ -X v` tracking polynomial parity. -/
@[expose] def fockPolyNeg {n : ℕ} :
    MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  aeval fun v : FockKernelVar n ↦ -X v

theorem fockPolyNeg_def {n : ℕ} :
    (fockPolyNeg : MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ) =
      aeval fun v : FockKernelVar n ↦ -X v := rfl

@[simp, grind =] theorem fockPolyNeg_X {n : ℕ} (v : FockKernelVar n) :
    fockPolyNeg (X v) = -X v := by rw [fockPolyNeg_def, aeval_X]

theorem fockPolyNeg_C {n : ℕ} (c : ℂ) : fockPolyNeg (n := n) (C c) = C c := by
  rw [fockPolyNeg_def, aeval_C, MvPolynomial.algebraMap_eq]

@[simp] theorem fockPolyNeg_fockPolyNeg {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ) :
    fockPolyNeg (fockPolyNeg P) = P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp]

@[simp, grind =] theorem evalFockPoly_fockPolyNeg {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ)
    (z w : Fin n → ℂ) : evalFockPoly (fockPolyNeg P) z w = evalFockPoly P (-z) (-w) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ v hp => cases v <;> simp [hp]

/-- Variable-swap `ℂ`-algebra endomorphism exchanging `(z, conj z)` with `(w, conj w)`. -/
@[expose] def fockPolySwap {n : ℕ} :
    MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  rename fun v : FockKernelVar n ↦ match v with
    | .z i => .w i | .zBar i => .wBar i | .w i => .z i | .wBar i => .zBar i

theorem fockPolySwap_def {n : ℕ} :
    (fockPolySwap : MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ) =
      rename fun v : FockKernelVar n ↦ match v with
        | .z i => .w i | .zBar i => .wBar i | .w i => .z i | .wBar i => .zBar i := rfl

@[simp, grind =] theorem fockPolySwap_X_z {n : ℕ} (i : Fin n) :
    fockPolySwap (X (.z i)) = X (.w i) := by rw [fockPolySwap_def, rename_X]

@[simp, grind =] theorem fockPolySwap_X_zBar {n : ℕ} (i : Fin n) :
    fockPolySwap (X (.zBar i)) = X (.wBar i) := by rw [fockPolySwap_def, rename_X]

@[simp, grind =] theorem fockPolySwap_X_w {n : ℕ} (i : Fin n) :
    fockPolySwap (X (.w i)) = X (.z i) := by rw [fockPolySwap_def, rename_X]

@[simp, grind =] theorem fockPolySwap_X_wBar {n : ℕ} (i : Fin n) :
    fockPolySwap (X (.wBar i)) = X (.zBar i) := by rw [fockPolySwap_def, rename_X]

theorem fockPolySwap_C {n : ℕ} (c : ℂ) : fockPolySwap (n := n) (C c) = C c := by
  rw [fockPolySwap_def, rename_C]

@[simp, grind =] theorem evalFockPoly_fockPolySwap {n : ℕ} (P : MvPolynomial (FockKernelVar n) ℂ)
    (z w : Fin n → ℂ) : evalFockPoly (fockPolySwap P) z w = evalFockPoly P w z := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ v hp => cases v <;> simp [hp]

/-- Tangential embedding `MvPolynomial (FockKernelVar m) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ`
for `m ≤ n`. -/
@[expose] def fockPolyLift {m n : ℕ} (hm : m ≤ n) :
    MvPolynomial (FockKernelVar m) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  rename fun v : FockKernelVar m ↦ match v with
    | .z i => .z (Fin.castLE hm i) | .zBar i => .zBar (Fin.castLE hm i)
    | .w i => .w (Fin.castLE hm i) | .wBar i => .wBar (Fin.castLE hm i)

theorem fockPolyLift_def {m n : ℕ} (hm : m ≤ n) :
    fockPolyLift hm = rename fun v : FockKernelVar m ↦ match v with
      | .z i => .z (Fin.castLE hm i) | .zBar i => .zBar (Fin.castLE hm i)
      | .w i => .w (Fin.castLE hm i) | .wBar i => .wBar (Fin.castLE hm i) := rfl

@[simp, grind =] theorem fockPolyLift_X_z {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    fockPolyLift hm (X (.z i)) = X (.z (Fin.castLE hm i)) := by rw [fockPolyLift_def, rename_X]

@[simp, grind =] theorem fockPolyLift_X_zBar {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    fockPolyLift hm (X (.zBar i)) = X (.zBar (Fin.castLE hm i)) := by
  rw [fockPolyLift_def, rename_X]

@[simp, grind =] theorem fockPolyLift_X_w {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    fockPolyLift hm (X (.w i)) = X (.w (Fin.castLE hm i)) := by rw [fockPolyLift_def, rename_X]

@[simp, grind =] theorem fockPolyLift_X_wBar {m n : ℕ} (hm : m ≤ n) (i : Fin m) :
    fockPolyLift hm (X (.wBar i)) = X (.wBar (Fin.castLE hm i)) := by
  rw [fockPolyLift_def, rename_X]

theorem fockPolyLift_C {m n : ℕ} (hm : m ≤ n) (c : ℂ) :
    fockPolyLift hm (C c) = C c := by rw [fockPolyLift_def, rename_C]

@[simp, grind =] theorem evalFockPoly_fockPolyLift {m n : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (FockKernelVar m) ℂ) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyLift hm P) z w =
      evalFockPoly P (fockTangentialProj hm z) (fockTangentialProj hm w) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ v hp => cases v <;> simp [hp]

/-- `fockPolyLift` does not increase total degree. -/
theorem totalDegree_fockPolyLift_le {m n : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (FockKernelVar m) ℂ) :
    (fockPolyLift hm P).totalDegree ≤ P.totalDegree := totalDegree_rename_le _ P

/-- `fockPolyLift` commutes with `fockPolyNeg`. -/
theorem fockPolyNeg_fockPolyLift {m n : ℕ} (hm : m ≤ n) (P : MvPolynomial (FockKernelVar m) ℂ) :
    fockPolyNeg (fockPolyLift hm P) = fockPolyLift hm (fockPolyNeg P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ v hp => cases v <;> simp [hp]

/-- Algebra endomorphism zeroing left normal variables (`m ≤ j.1`). -/
@[expose] def fockPolyKillNormalLeft (m : ℕ) {n : ℕ} :
    MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  aeval fun v : FockKernelVar n ↦ match v with
    | .z i => if i.val < m then X (.z i) else 0 | .zBar i => if i.val < m then X (.zBar i) else 0
    | .w i => X (.w i) | .wBar i => X (.wBar i)

/-- Algebra endomorphism zeroing right normal variables (`m ≤ j.1`). -/
@[expose] def fockPolyKillNormalRight (m : ℕ) {n : ℕ} :
    MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  aeval fun v : FockKernelVar n ↦ match v with
    | .z i => X (.z i) | .zBar i => X (.zBar i)
    | .w i => if i.val < m then X (.w i) else 0 | .wBar i => if i.val < m then X (.wBar i) else 0

theorem fockPolyKillNormalLeft_def (m : ℕ) {n : ℕ} :
    (fockPolyKillNormalLeft m :
        MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ) =
      aeval fun v : FockKernelVar n ↦ match v with
        | .z i => if i.val < m then X (.z i) else 0 | .zBar i => if i.val < m then X
            (.zBar i) else 0
        | .w i => X (.w i) | .wBar i => X (.wBar i) := rfl

theorem fockPolyKillNormalRight_def (m : ℕ) {n : ℕ} :
    (fockPolyKillNormalRight m :
        MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ) =
      aeval fun v : FockKernelVar n ↦ match v with
        | .z i => X (.z i) | .zBar i => X (.zBar i)
        | .w i => if i.val < m then X (.w i) else 0
        | .wBar i => if i.val < m then X (.wBar i) else 0 := rfl

@[simp, grind =] theorem evalFockPoly_fockPolyKillNormalLeft {m n : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyKillNormalLeft m P) z w =
      evalFockPoly P (fockSubspaceIncl m n (fockTangentialProj hm z)) w := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [fockPolyKillNormalLeft_def] | add _ _ hp hq => simp [hp, hq]
  | mul_X _ v hp =>
    simp only [map_mul, evalFockPoly_mul, hp]
    cases v with
    | z i | zBar i =>
      rw [fockPolyKillNormalLeft_def, aeval_X]; by_cases hi : i.val < m <;> simp [hi]
    | w _ | wBar _ => simp [fockPolyKillNormalLeft_def]

@[simp, grind =] theorem evalFockPoly_fockPolyKillNormalRight {m n : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    evalFockPoly (fockPolyKillNormalRight m P) z w =
      evalFockPoly P z (fockSubspaceIncl m n (fockTangentialProj hm w)) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [fockPolyKillNormalRight_def] | add _ _ hp hq => simp [hp, hq]
  | mul_X _ v hp =>
    simp only [map_mul, evalFockPoly_mul, hp]
    cases v with
    | z _ | zBar _ => simp [fockPolyKillNormalRight_def]
    | w i | wBar i =>
      rw [fockPolyKillNormalRight_def, aeval_X]; by_cases hi : i.val < m <;> simp [hi]

/-- Evaluation `evalFockPoly` is injective: polynomials agreeing on all `ℂ^n × ℂ^n` are equal. -/
theorem evalFockPoly_injective {n : ℕ} : Function.Injective (evalFockPoly (n := n)) := by
  let toR : MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
    aeval fun v ↦ match v with
      | .z i => X (.z i) + C I * X (.zBar i) | .zBar i => X (.z i) - C I * X (.zBar i)
      | .w i => X (.w i) + C I * X (.wBar i) | .wBar i => X (.w i) - C I * X (.wBar i)
  let fromR : MvPolynomial (FockKernelVar n) ℂ →ₐ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
    aeval fun v ↦ match v with
      | .z i => fockPolyReZ i | .zBar i => fockPolyImZ i
      | .w i => fockPolyReW i | .wBar i => fockPolyImW i
  have hpair : ∀ u v : MvPolynomial (FockKernelVar n) ℂ,
      C (2 : ℂ)⁻¹ * (u + v) + C I * (C (-(I / 2)) * (u - v)) = u ∧
      C (2 : ℂ)⁻¹ * (u + v) - C I * (C (-(I / 2)) * (u - v)) = v := fun u v ↦ by
    have h1 : (C (2 : ℂ)⁻¹ : MvPolynomial (FockKernelVar n) ℂ) + C I * C (-(I / 2)) = 1 := by
      rw [← map_mul, ← map_add, show (2 : ℂ)⁻¹ + I * -(I / 2) = 1 from by
        have hI := Complex.I_sq; linear_combination -(1 / 2 : ℂ) * hI, map_one]
    have h2 : (C (2 : ℂ)⁻¹ : MvPolynomial (FockKernelVar n) ℂ) - C I * C (-(I / 2)) = 0 := by
      rw [← map_mul, ← map_sub, show (2 : ℂ)⁻¹ - I * -(I / 2) = 0 from by
        have hI := Complex.I_sq; linear_combination (1 / 2 : ℂ) * hI, map_zero]
    exact ⟨by linear_combination u * h1 + v * h2, by linear_combination u * h2 + v * h1⟩
  have hinv : ∀ P, fromR (toR P) = P := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C _ => simp [toR, fromR] | add _ _ hp hq => simp [hp, hq]
    | mul_X _ v hp =>
      rw [map_mul, map_mul, hp]; congr 1
      cases v <;> simp only [toR, fromR, aeval_X, map_add, map_sub, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq, fockPolyReZ, fockPolyImZ, fockPolyReW, fockPolyImW]
      · exact (hpair _ _).1
      · exact (hpair _ _).2
      · exact (hpair _ _).1
      · exact (hpair _ _).2
  have hev : ∀ (P) (r : FockKernelVar n → ℝ), eval (fun v ↦ (r v : ℂ)) (toR P) =
      evalFockPoly P (fun i ↦ (r (.z i) : ℂ) + I * (r (.zBar i) : ℂ))
        (fun i ↦ (r (.w i) : ℂ) + I * (r (.wBar i) : ℂ)) := fun P r ↦ by
    induction P using MvPolynomial.induction_on with
    | C _ => simp [toR] | add _ _ hp hq => simp [hp, hq]
    | mul_X _ v hp =>
      simp only [map_mul, evalFockPoly_mul, hp]; congr 1
      cases v <;> simp [toR, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] <;> ring
  intro P Q hPQ
  have hreal : toR P = toR Q :=
    MvPolynomial.funext_set (fun _ ↦ Set.range (fun r : ℝ ↦ (r : ℂ)))
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx ↦ by
        choose r hr using fun v ↦ hx v (Set.mem_univ v)
        rw [show x = fun v ↦ (r v : ℂ) from funext fun v ↦ (hr v).symm, hev, hev]
        exact congrFun (congrFun hPQ _) _
  rw [← hinv P, ← hinv Q, hreal]

/-- Pointwise evaluation characterization of equality in `MvPolynomial (FockKernelVar n) ℂ`. -/
theorem evalFockPoly_eq_iff {n : ℕ} {P Q : MvPolynomial (FockKernelVar n) ℂ} :
    (∀ z w : Fin n → ℂ, evalFockPoly P z w = evalFockPoly Q z w) ↔ P = Q :=
  ⟨fun h ↦ evalFockPoly_injective (funext fun z ↦ funext fun w ↦ h z w), fun h _ _ ↦ by rw [h]⟩

/-! ### 2. One-Dimensional Bargmann–Fock Gaussian Wick Moment Identity -/

private lemma integrable_norm_pow_mul_exp_gaussianPlanar (k : ℕ) (C : ℝ) :
    Integrable (fun u : ℂ ↦ ‖u‖ ^ k * Real.exp (C * ‖u‖)) (gaussianPlanarMeasure Real.pi) := by
  have hpos : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hbase : Integrable (fun u : ℂ ↦ (Real.pi / 2 / Real.pi) *
      Real.exp (-(Real.pi / 2) * ‖u‖ ^ 2) * ‖u‖ ^ k) volume :=
    ((integrable_gaussianPlanarMeasure_iff hpos.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hpos k)).congr
      (ae_of_all _ fun u ↦ by simp [smul_eq_mul, mul_assoc])
  rw [integrable_gaussianPlanarMeasure_iff Real.pi_pos.le]
  refine (hbase.const_mul (2 * Real.exp (C ^ 2 / (2 * Real.pi)))).mono' (by fun_prop)
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : C * ‖u‖ ≤ (Real.pi / 2) * ‖u‖ ^ 2 + C ^ 2 / (2 * Real.pi) := by
    have hnn : 0 ≤ (Real.pi / 2) * (‖u‖ - C / Real.pi) ^ 2 := by positivity
    have hid : (Real.pi / 2) * (‖u‖ - C / Real.pi) ^ 2 =
        (Real.pi / 2) * ‖u‖ ^ 2 + C ^ 2 / (2 * Real.pi) - C * ‖u‖ := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have hexp : Real.exp (-Real.pi * ‖u‖ ^ 2) * Real.exp (C * ‖u‖) ≤
      Real.exp (C ^ 2 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2) * ‖u‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  simp only [smul_eq_mul, div_self Real.pi_pos.ne', one_mul,
    show Real.pi / 2 / Real.pi = 2⁻¹ by field_simp [Real.pi_pos.ne']]
  calc Real.exp (-Real.pi * ‖u‖ ^ 2) * (‖u‖ ^ k * Real.exp (C * ‖u‖))
      = ‖u‖ ^ k * (Real.exp (-Real.pi * ‖u‖ ^ 2) * Real.exp (C * ‖u‖)) := by ring
    _ ≤ ‖u‖ ^ k * (Real.exp (C ^ 2 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2) * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

private lemma integrable_conj_pow_mul_pow_exp_gaussianPlanar (p q : ℕ) (ξ : ℂ) :
    Integrable (fun u : ℂ ↦ conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * ξ * u))
      (gaussianPlanarMeasure Real.pi) := by
  refine (integrable_norm_pow_mul_exp_gaussianPlanar (p + q) (Real.pi * ‖ξ‖)).mono' (by fun_prop)
    (ae_of_all _ fun u ↦ ?_)
  simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_exp]
  rw [mul_comm (‖u‖ ^ q), ← pow_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| (Complex.re_le_norm _).trans <| by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, le_rfl])
    (by positivity)

private lemma integral_conj_pow_mul_pow_exp_gaussianPlanar (p q : ℕ) (ξ : ℂ) :
    (∫ u : ℂ, conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * ξ * u)
        ∂gaussianPlanarMeasure Real.pi) =
      if p ≤ q then
        (p.factorial : ℂ) * (q.choose p : ℂ) * (Real.pi : ℂ)⁻¹ ^ p * ξ ^ (q - p)
      else 0 := by
  let f : ℕ → ℂ → ℂ := fun r u ↦
    ((Real.pi : ℂ) * ξ) ^ r / (r.factorial : ℂ) * (conj u ^ q * u ^ (p + r))
  have hpoint : ∀ u : ℂ, conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * ξ * u) =
      ∑' r : ℕ, f r u := fun u ↦ by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    exact tsum_congr fun r ↦ by dsimp only [f]; rw [mul_pow, pow_add]; ring
  have hmeas : ∀ r : ℕ, AEStronglyMeasurable (f r) (gaussianPlanarMeasure Real.pi) :=
    fun r ↦ (by fun_prop : Continuous (f r)).aestronglyMeasurable
  have hsum_enorm : (∑' r : ℕ, ∫⁻ u : ℂ, ‖f r u‖ₑ ∂gaussianPlanarMeasure Real.pi) ≠ ∞ := by
    rw [← lintegral_tsum fun r ↦ (hmeas r).eNorm]
    refine ne_top_of_le_ne_top
      (integrable_norm_pow_mul_exp_gaussianPlanar (p + q) ‖(Real.pi : ℂ) * ξ‖).2.ne
      (lintegral_mono fun u ↦ ?_)
    have hexp_hs : HasSum (fun r : ℕ ↦ (‖(Real.pi : ℂ) * ξ‖ * ‖u‖) ^ r / (r.factorial : ℝ))
        (Real.exp (‖(Real.pi : ℂ) * ξ‖ * ‖u‖)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    simp_rw [show ∀ r : ℕ, ‖f r u‖ₑ =
        ENNReal.ofReal (‖u‖ ^ (p + q) * ((‖(Real.pi : ℂ) * ξ‖ * ‖u‖) ^ r / r.factorial)) from
      fun r ↦ by
        rw [← ofReal_norm]; congr 1; dsimp only [f]
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_natCast]
        rw [mul_pow, pow_add, pow_add]; ring]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hexp_hs.mul_left _).summable,
      tsum_mul_left, hexp_hs.tsum_eq, Real.eNorm_of_nonneg (by positivity)]
  simp_rw [hpoint]; rw [integral_tsum hmeas hsum_enorm]
  simp_rw [show ∀ r : ℕ, (∫ u : ℂ, f r u ∂gaussianPlanarMeasure Real.pi) =
      if q = p + r then
        ((Real.pi : ℂ) * ξ) ^ r / (r.factorial : ℂ) * ((q.factorial : ℂ) / (Real.pi : ℂ) ^ q)
      else 0 from fun r ↦ by
    dsimp only [f]
    rw [integral_const_mul, integral_conj_pow_mul_pow_gaussianPlanarMeasure Real.pi_pos q (p + r)]
    by_cases hq : q = p + r <;> simp [hq]]
  by_cases hpq : p ≤ q
  · rw [ite_eq_left hpq, tsum_eq_single (q - p) fun r hr ↦ ite_eq_right (by omega),
      ite_eq_left (by omega)]
    have hfp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hfs : ((q - p).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - p))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hch : (q.factorial : ℂ) =
        (q.choose p : ℂ) * (p.factorial : ℂ) * ((q - p).factorial : ℂ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hpq).symm
    rw [mul_pow, inv_pow, show (Real.pi : ℂ) ^ q = (Real.pi : ℂ) ^ (q - p) * (Real.pi : ℂ) ^ p
      from by rw [← pow_add, Nat.sub_add_cancel hpq], hch]
    field_simp [hfp, hfs, hpi]
  · rw [ite_eq_right hpq]
    simp_rw [show ∀ r : ℕ, (if q = p + r then
        ((Real.pi : ℂ) * ξ) ^ r / (r.factorial : ℂ) * ((q.factorial : ℂ) / (Real.pi : ℂ) ^ q)
      else 0) = 0 from fun r ↦ ite_eq_right (by omega)]
    exact tsum_zero

private lemma wick_translate_expand (a b : ℕ) (z w' u : ℂ) :
    (u + z) ^ a * conj (u + z) ^ b * Complex.exp (-(Real.pi : ℂ) * u * (conj u + conj z - w')) =
      (Real.pi / Real.pi * Real.exp (-Real.pi * ‖u‖ ^ 2)) •
        ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          ((a.choose p : ℂ) * (b.choose q : ℂ) * z ^ (a - p) * conj z ^ (b - q)) *
            (conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * (w' - conj z) * u)) := by
  have hexp : Complex.exp (-(Real.pi : ℂ) * u * (conj u + conj z - w')) =
      (Real.pi / Real.pi * Real.exp (-Real.pi * ‖u‖ ^ 2) : ℝ) *
        Complex.exp ((Real.pi : ℂ) * (w' - conj z) * u) := by
    rw [div_self Real.pi_pos.ne', one_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  rw [Complex.real_smul, hexp, map_add]
  rw [mul_left_comm ((u + z) ^ a * (conj u + conj z) ^ b)
    ((Real.pi / Real.pi * Real.exp (-Real.pi * ‖u‖ ^ 2) : ℝ) : ℂ)]
  congr 1; rw [add_pow, add_pow, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Integrability of the 1D Bargmann–Fock Wick integrand with respect to Lebesgue `volume`. -/
theorem integrable_pow_mul_conj_pow_exp_wick (a b : ℕ) (z w' : ℂ) :
    Integrable (fun u : ℂ ↦
      u ^ a * conj u ^ b * Complex.exp (-(Real.pi : ℂ) * (u - z) * (conj u - w'))) volume := by
  have hrew : (fun u : ℂ ↦
      u ^ a * conj u ^ b * Complex.exp (-(Real.pi : ℂ) * (u - z) * (conj u - w'))) =
      fun u ↦ (fun v ↦ (v + z) ^ a * conj (v + z) ^ b *
        Complex.exp (-(Real.pi : ℂ) * v * (conj v + conj z - w'))) (u - z) :=
    funext fun u ↦ by dsimp only; rw [sub_add_cancel, map_sub]; ring_nf
  rw [hrew]
  suffices Integrable (fun v : ℂ ↦ (v + z) ^ a * conj (v + z) ^ b *
      Complex.exp (-(Real.pi : ℂ) * v * (conj v + conj z - w'))) volume from
    this.comp_sub_right z
  simp_rw [wick_translate_expand, ← integrable_gaussianPlanarMeasure_iff Real.pi_pos.le]
  exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
    (integrable_conj_pow_mul_pow_exp_gaussianPlanar p q (w' - conj z)).const_mul _

/-- Exact 1D Bargmann–Fock Gaussian Wick moment identity. -/
theorem integral_pow_mul_conj_pow_exp_wick (a b : ℕ) (z w' : ℂ) :
    (∫ u : ℂ, u ^ a * conj u ^ b * Complex.exp (-(Real.pi : ℂ) * (u - z) * (conj u - w'))) =
      ∑ k ∈ Finset.range (min a b + 1),
        (k.factorial : ℂ) * (a.choose k : ℂ) * (b.choose k : ℂ) * (Real.pi : ℂ)⁻¹ ^ k *
          z ^ (a - k) * w' ^ (b - k) := by
  have hint : ∀ p q : ℕ, Integrable (fun u : ℂ ↦
      ((a.choose p : ℂ) * (b.choose q : ℂ) * z ^ (a - p) * conj z ^ (b - q)) *
        (conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * (w' - conj z) * u)))
      (gaussianPlanarMeasure Real.pi) :=
    fun p q ↦ (integrable_conj_pow_mul_pow_exp_gaussianPlanar p q (w' - conj z)).const_mul _
  rw [← integral_add_right_eq_self (fun u : ℂ ↦
      u ^ a * conj u ^ b * Complex.exp (-(Real.pi : ℂ) * (u - z) * (conj u - w'))) z]
  have htrans : (∫ u : ℂ, (u + z) ^ a * conj (u + z) ^ b *
        Complex.exp (-(Real.pi : ℂ) * (u + z - z) * (conj (u + z) - w'))) =
      ∫ u : ℂ, ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        ((a.choose p : ℂ) * (b.choose q : ℂ) * z ^ (a - p) * conj z ^ (b - q)) *
          (conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * (w' - conj z) * u))
        ∂gaussianPlanarMeasure Real.pi := by
    rw [gaussianPlanarMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPlanarDensity Real.pi)
      (ae_of_all _ fun _ ↦ by rw [gaussianPlanarDensity_apply]; exact ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only
      rw [add_sub_cancel_right, show conj (u + z) - w' = conj u + conj z - w' by rw [map_add],
        wick_translate_expand, gaussianPlanarDensity_apply, ENNReal.toReal_ofReal (by positivity)])
  rw [htrans, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  have hinner : ∀ p ∈ Finset.range (a + 1),
      (∫ u : ℂ, ∑ q ∈ Finset.range (b + 1),
          ((a.choose p : ℂ) * (b.choose q : ℂ) * z ^ (a - p) * conj z ^ (b - q)) *
            (conj u ^ q * u ^ p * Complex.exp ((Real.pi : ℂ) * (w' - conj z) * u))
        ∂gaussianPlanarMeasure Real.pi) =
      if p ≤ b then (p.factorial : ℂ) * (a.choose p : ℂ) * (b.choose p : ℂ) *
        (Real.pi : ℂ)⁻¹ ^ p * z ^ (a - p) * w' ^ (b - p) else 0 := fun p _ ↦ by
    rw [integral_finsetSum _ fun q _ ↦ hint p q]
    simp_rw [integral_const_mul, integral_conj_pow_mul_pow_exp_gaussianPlanar]
    by_cases hpb : p ≤ b
    · rw [ite_eq_left hpb, ← Finset.sum_subset (fun q hq ↦ Finset.mem_range.mpr
          (Finset.mem_Ico.mp hq).2) fun q hq hnot ↦ by
        rw [ite_eq_right (fun h ↦ hnot (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hq⟩)), mul_zero]]
      have hbij : (∑ q ∈ Finset.Ico p (b + 1),
          (a.choose p : ℂ) * (b.choose q : ℂ) * z ^ (a - p) * conj z ^ (b - q) *
            if p ≤ q then (p.factorial : ℂ) * (q.choose p : ℂ) * (Real.pi : ℂ)⁻¹ ^ p *
              (w' - conj z) ^ (q - p) else 0) =
          ∑ j ∈ Finset.range (b - p + 1),
            (p.factorial : ℂ) * (a.choose p : ℂ) * (b.choose p : ℂ) * (Real.pi : ℂ)⁻¹ ^ p *
              z ^ (a - p) *
              ((w' - conj z) ^ j * conj z ^ ((b - p) - j) * ((b - p).choose j : ℂ)) := by
        refine Finset.sum_nbij' (fun q ↦ q - p) (fun j ↦ p + j)
          (fun q hq ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hq ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
          (fun q hq ↦ by simp only [Finset.mem_Ico] at hq; omega) (fun _ _ ↦ by omega) fun q hq ↦ ?_
        have hpq : p ≤ q := (Finset.mem_Ico.mp hq).1
        have hch : (b.choose q : ℂ) * (q.choose p : ℂ) =
            (b.choose p : ℂ) * ((b - p).choose (q - p) : ℂ) := by
          exact_mod_cast Nat.choose_mul (n := b) hpq
        rw [ite_eq_left hpq, show b - q = (b - p) - (q - p) by omega]
        linear_combination (p.factorial : ℂ) * (a.choose p : ℂ) * (Real.pi : ℂ)⁻¹ ^ p *
          z ^ (a - p) * conj z ^ ((b - p) - (q - p)) * (w' - conj z) ^ (q - p) * hch
      rw [hbij, ← Finset.mul_sum, ← add_pow, sub_add_cancel]
    · rw [ite_eq_right hpb]
      exact Finset.sum_eq_zero fun q hq ↦ by
        rw [ite_eq_right (by have := Finset.mem_range.mp hq; omega), mul_zero]
  rw [Finset.sum_congr rfl hinner,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left a b)))
      fun p hp hnot ↦ by
        have := Finset.mem_range.mp hp
        rw [ite_eq_right (fun h ↦ hnot (Finset.mem_range.mpr (by omega)))]]
  exact Finset.sum_congr rfl fun p hp ↦
    ite_eq_left (by have := Finset.mem_range.mp hp; omega)

/-! ### 3. Algebraic Wick Contraction Operators in `n` Complex Dimensions -/

/-- One-dimensional algebraic Wick contraction polynomial corresponding to
`∫ u, u ^ a * conj u ^ b * exp (-π * (u - p) * (conj u - q))`. -/
@[expose] def wickPoly1D {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) (a b : ℕ) :
    MvPolynomial (FockKernelVar n) ℂ :=
  ∑ k ∈ Finset.range (min a b + 1),
    C ((k.factorial : ℂ) * (a.choose k : ℂ) * (b.choose k : ℂ) * (Real.pi : ℂ)⁻¹ ^ k) *
      p ^ (a - k) * q ^ (b - k)

theorem wickPoly1D_def {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) (a b : ℕ) :
    wickPoly1D p q a b = ∑ k ∈ Finset.range (min a b + 1),
      C ((k.factorial : ℂ) * (a.choose k : ℂ) * (b.choose k : ℂ) * (Real.pi : ℂ)⁻¹ ^ k) *
        p ^ (a - k) * q ^ (b - k) := rfl

@[simp] theorem wickPoly1D_zero_zero {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) :
    wickPoly1D p q 0 0 = 1 := by simp [wickPoly1D_def]

@[simp] theorem wickPoly1D_one_zero {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) :
    wickPoly1D p q 1 0 = p := by simp [wickPoly1D_def]

@[simp] theorem wickPoly1D_zero_one {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) :
    wickPoly1D p q 0 1 = q := by simp [wickPoly1D_def]

@[simp] theorem wickPoly1D_two_zero {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) :
    wickPoly1D p q 2 0 = p ^ 2 := by simp [wickPoly1D_def]

@[simp] theorem wickPoly1D_zero_two {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) :
    wickPoly1D p q 0 2 = q ^ 2 := by simp [wickPoly1D_def]

@[simp] theorem wickPoly1D_one_one {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) :
    wickPoly1D p q 1 1 = p * q + C (Real.pi : ℂ)⁻¹ := by
  simp [wickPoly1D_def, Finset.sum_range_succ]

/-- Pointwise evaluation of `wickPoly1D` matches the 1D Gaussian Wick integral. -/
theorem evalFockPoly_wickPoly1D {n : ℕ} (p q : MvPolynomial (FockKernelVar n) ℂ) (a b : ℕ)
    (z w : Fin n → ℂ) :
    evalFockPoly (wickPoly1D p q a b) z w =
      ∫ u : ℂ, u ^ a * conj u ^ b *
        Complex.exp (-(Real.pi : ℂ) * (u - evalFockPoly p z w) *
          (conj u - evalFockPoly q z w)) := by
  rw [integral_pow_mul_conj_pow_exp_wick, wickPoly1D_def, evalFockPoly_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [evalFockPoly_mul, evalFockPoly_C, evalFockPoly_pow]

/-- Total degree bound for `wickPoly1D p q a b` when `p, q` have total degree at most `1`. -/
theorem totalDegree_wickPoly1D_le {n : ℕ} {p q : MvPolynomial (FockKernelVar n) ℂ}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) (a b : ℕ) :
    (wickPoly1D p q a b).totalDegree ≤ a + b := by
  rw [wickPoly1D_def]; refine totalDegree_finsetSum_le fun k _ ↦ ?_
  refine (totalDegree_mul _ _).trans <| (add_le_add (totalDegree_mul _ _)
    (totalDegree_pow q (b - k))).trans ?_
  rw [totalDegree_C, zero_add]
  have h1 : (p ^ (a - k)).totalDegree ≤ a - k := (totalDegree_pow p (a - k)).trans (by nlinarith)
  have h2 : (b - k) * q.totalDegree ≤ b - k := by nlinarith
  omega

/-- Variable exclusion propagation through `wickPoly1D`. -/
theorem notMem_vars_wickPoly1D {n : ℕ} {v : FockKernelVar n}
    {p q : MvPolynomial (FockKernelVar n) ℂ} (hp : v ∉ p.vars) (hq : v ∉ q.vars) (a b : ℕ) :
    v ∉ (wickPoly1D p q a b).vars := fun hv ↦ by
  rw [wickPoly1D_def] at hv
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
  rcases Finset.mem_union.mp (vars_mul _ _ hk) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hC | h3
    · rw [vars_C] at hC; simp at hC
    · exact hp (vars_pow p (a - k) h3)
  · exact hq (vars_pow q (b - k) h2)

private def fockWickCompMonomial {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (d₁ d₂ : FockKernelVar n →₀ ℕ) : MvPolynomial (FockKernelVar n) ℂ :=
  (∏ i : Fin n, X (.z i) ^ d₁ (.z i) * X (.zBar i) ^ d₁ (.zBar i)) *
    (∏ i : Fin n, X (.w i) ^ d₂ (.w i) * X (.wBar i) ^ d₂ (.wBar i)) *
    ∏ i : Fin n, wickPoly1D (p i) (q i) (d₁ (.w i) + d₂ (.z i)) (d₁ (.wBar i) + d₂ (.zBar i))

/-- Generic `n`-dimensional bilinear Gaussian Wick contraction operator centered at `(p, q)`. -/
def fockWickComp {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ) :
    MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ]
      MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  (Finsupp.lsum ℂ fun d₁ ↦ LinearMap.toSpanSingleton ℂ _ <|
    (Finsupp.lsum ℂ fun d₂ ↦ LinearMap.toSpanSingleton ℂ _ (fockWickCompMonomial p q d₁ d₂)).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private lemma fockWickComp_monomial {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (d₁ d₂ : FockKernelVar n →₀ ℕ) (c₁ c₂ : ℂ) :
    fockWickComp p q (monomial d₁ c₁) (monomial d₂ c₂) =
      C (c₁ * c₂) * fockWickCompMonomial p q d₁ d₂ := by
  simp only [fockWickComp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AddMonoidAlgebra.coeffLinearEquiv_apply, monomial, AddMonoidAlgebra.lsingle_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, smul_eq_C_mul, map_mul, mul_assoc]

/-- Action of `fockWickComp p q 1` on a single monomial `monomial d c`. -/
theorem fockWickComp_one_monomial {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (d : FockKernelVar n →₀ ℕ) (c : ℂ) :
    fockWickComp p q 1 (monomial d c) =
      C c * (∏ i : Fin n, X (.w i) ^ d (.w i) * X (.wBar i) ^ d (.wBar i)) *
        ∏ i : Fin n, wickPoly1D (p i) (q i) (d (.z i)) (d (.zBar i)) := by
  rw [show (1 : MvPolynomial (FockKernelVar n) ℂ) = monomial 0 1 from rfl,
    fockWickComp_monomial, fockWickCompMonomial]
  simp only [one_mul, FunLike.coe_zero, Pi.zero_apply, pow_zero, mul_one,
    Finset.prod_const_one, zero_add, mul_assoc]

private lemma sum_finsupp_fockKernelVar {n : ℕ} (d : FockKernelVar n →₀ ℕ) :
    d.sum (fun _ k ↦ k) = ∑ i : Fin n, (d (.z i) + d (.zBar i) + d (.w i) + d (.wBar i)) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← (fockKernelVarEquiv n).symm.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fockKernelVarEquiv, Equiv.coe_fn_symm_mk, Finset.sum_add_distrib]; omega

/-- Total degree bound for `fockWickComp p q` when all center components have degree at most `1`. -/
theorem totalDegree_fockWickComp_le {n : ℕ}
    {p q : Fin n → MvPolynomial (FockKernelVar n) ℂ}
    (hp : ∀ i, (p i).totalDegree ≤ 1) (hq : ∀ i, (q i).totalDegree ≤ 1)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) :
    (fockWickComp p q A₁ A₂).totalDegree ≤ A₁.totalDegree + A₂.totalDegree := by
  conv_lhs => rw [A₁.as_sum, A₂.as_sum]
  simp only [map_sum, LinearMap.sum_apply, fockWickComp_monomial]
  refine totalDegree_finsetSum_le fun d₂ hd₂ ↦ totalDegree_finsetSum_le fun d₁ hd₁ ↦
    (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]
      have hpair : ∀ (v₁ v₂ : Fin n → FockKernelVar n) (e : FockKernelVar n →₀ ℕ),
          (∏ i : Fin n, X (v₁ i) ^ e (v₁ i) * X (v₂ i) ^ e (v₂ i) :
            MvPolynomial (FockKernelVar n) ℂ).totalDegree ≤ ∑ i, (e (v₁ i) + e (v₂ i)) :=
        fun v₁ v₂ e ↦ (totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun i _ ↦
          (totalDegree_mul _ _).trans <| add_le_add
            ((totalDegree_pow _ _).trans (by simp [totalDegree_X]))
            ((totalDegree_pow _ _).trans (by simp [totalDegree_X]))
      have hm : (fockWickCompMonomial p q d₁ d₂).totalDegree ≤
          (d₁.sum fun _ k ↦ k) + (d₂.sum fun _ k ↦ k) := by
        rw [fockWickCompMonomial]
        refine (totalDegree_mul _ _).trans <| (add_le_add (totalDegree_mul _ _) le_rfl).trans <|
          (add_le_add (add_le_add (hpair .z .zBar d₁) (hpair .w .wBar d₂))
            ((totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun i _ ↦
              totalDegree_wickPoly1D_le (hp i) (hq i) _ _)).trans ?_
        rw [sum_finsupp_fockKernelVar d₁, sum_finsupp_fockKernelVar d₂, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by omega
      exact hm.trans <| add_le_add
        (Finset.le_sup (f := fun s : FockKernelVar n →₀ ℕ ↦ s.sum fun _ k ↦ k) hd₁)
        (Finset.le_sup (f := fun s : FockKernelVar n →₀ ℕ ↦ s.sum fun _ k ↦ k) hd₂)

/-- Coordinate factorization of `evalFockPoly (monomial d c) z w`. -/
theorem evalFockPoly_monomial_split {n : ℕ} (d : FockKernelVar n →₀ ℕ) (c : ℂ)
    (z w : Fin n → ℂ) :
    evalFockPoly (monomial d c) z w =
      c * (∏ i : Fin n, z i ^ d (.z i) * conj (z i) ^ d (.zBar i)) *
        (∏ i : Fin n, w i ^ d (.w i) * conj (w i) ^ d (.wBar i)) := by
  rw [monomial_eq, evalFockPoly_mul, evalFockPoly_C, Finsupp.prod, evalFockPoly_prod,
    Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero, evalFockPoly_one],
    ← (fockKernelVarEquiv n).symm.prod_comp, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [fockKernelVarEquiv, Equiv.coe_fn_symm_mk, evalFockPoly_pow, evalFockPoly_X_z,
    evalFockPoly_X_zBar, evalFockPoly_X_w, evalFockPoly_X_wBar, Finset.prod_mul_distrib]; ring

/-- Integrability and exact `n`-dimensional Gaussian integral formula for `fockWickComp p q`. -/
theorem integrable_and_integral_fockWickComp {n : ℕ}
    (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    Integrable (fun u : Fin n → ℂ ↦
      evalFockPoly A₁ z u * evalFockPoly A₂ u w *
        ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
          (conj (u i) - evalFockPoly (q i) z w))) volume ∧
      (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * evalFockPoly A₂ u w *
        ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
          (conj (u i) - evalFockPoly (q i) z w))) =
        evalFockPoly (fockWickComp p q A₁ A₂) z w := by
  have hmon : ∀ (d₁ d₂ : FockKernelVar n →₀ ℕ) (c₁ c₂ : ℂ),
      Integrable (fun u : Fin n → ℂ ↦
        evalFockPoly (monomial d₁ c₁) z u * evalFockPoly (monomial d₂ c₂) u w *
          ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
            (conj (u i) - evalFockPoly (q i) z w))) volume ∧
      (∫ u : Fin n → ℂ,
        evalFockPoly (monomial d₁ c₁) z u * evalFockPoly (monomial d₂ c₂) u w *
          ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
            (conj (u i) - evalFockPoly (q i) z w))) =
        evalFockPoly (fockWickComp p q (monomial d₁ c₁) (monomial d₂ c₂)) z w := by
    intro d₁ d₂ c₁ c₂
    set Cext : ℂ := c₁ * c₂ *
      (∏ i : Fin n, z i ^ d₁ (.z i) * conj (z i) ^ d₁ (.zBar i)) *
      (∏ i : Fin n, w i ^ d₂ (.w i) * conj (w i) ^ d₂ (.wBar i))
    let f1d : Fin n → ℂ → ℂ := fun i t ↦
      t ^ (d₁ (.w i) + d₂ (.z i)) * conj t ^ (d₁ (.wBar i) + d₂ (.zBar i)) *
        Complex.exp (-(Real.pi : ℂ) * (t - evalFockPoly (p i) z w) *
          (conj t - evalFockPoly (q i) z w))
    have hfun : (fun u : Fin n → ℂ ↦
        evalFockPoly (monomial d₁ c₁) z u * evalFockPoly (monomial d₂ c₂) u w *
          ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
            (conj (u i) - evalFockPoly (q i) z w))) =
        fun u ↦ Cext * ∏ i : Fin n, f1d i (u i) := funext fun u ↦ by
      rw [evalFockPoly_monomial_split, evalFockPoly_monomial_split]
      have hpu : (∏ i : Fin n, u i ^ d₁ (.w i) * conj (u i) ^ d₁ (.wBar i)) *
          (∏ i : Fin n, u i ^ d₂ (.z i) * conj (u i) ^ d₂ (.zBar i)) *
          (∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
            (conj (u i) - evalFockPoly (q i) z w))) = ∏ i : Fin n, f1d i (u i) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [f1d]; rw [pow_add, pow_add]; ring
      dsimp only [Cext]; linear_combination
        (c₁ * c₂ * (∏ i : Fin n, z i ^ d₁ (.z i) * conj (z i) ^ d₁ (.zBar i)) *
          (∏ i : Fin n, w i ^ d₂ (.w i) * conj (w i) ^ d₂ (.wBar i))) * hpu
    rw [hfun]
    have hprod_int : Integrable (fun u : Fin n → ℂ ↦ ∏ i : Fin n, f1d i (u i)) volume := by
      rw [volume_pi]; exact Integrable.fintype_prod fun i ↦ integrable_pow_mul_conj_pow_exp_wick ..
    refine ⟨hprod_int.const_mul Cext, ?_⟩
    rw [integral_const_mul, volume_pi, integral_fintype_prod_eq_prod (f := f1d)]
    simp_rw [f1d, ← evalFockPoly_wickPoly1D]
    rw [fockWickComp_monomial, fockWickCompMonomial]
    simp only [evalFockPoly_mul, evalFockPoly_C, evalFockPoly_prod, evalFockPoly_pow,
      evalFockPoly_X_z, evalFockPoly_X_zBar, evalFockPoly_X_w, evalFockPoly_X_wBar, Cext]; ring
  have hdecomp : (fun u : Fin n → ℂ ↦
      evalFockPoly A₁ z u * evalFockPoly A₂ u w *
        ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
          (conj (u i) - evalFockPoly (q i) z w))) =
      fun u ↦ ∑ d₁ ∈ A₁.support, ∑ d₂ ∈ A₂.support,
        evalFockPoly (monomial d₁ (A₁.coeff d₁)) z u *
          evalFockPoly (monomial d₂ (A₂.coeff d₂)) u w *
          ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - evalFockPoly (p i) z w) *
            (conj (u i) - evalFockPoly (q i) z w)) := funext fun u ↦ by
    conv_lhs => rw [A₁.as_sum, A₂.as_sum]
    simp only [evalFockPoly_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hdecomp]
  refine ⟨integrable_finsetSum _ fun d₁ _ ↦
    integrable_finsetSum _ fun d₂ _ ↦ (hmon d₁ d₂ _ _).1, ?_⟩
  rw [integral_finsetSum _ fun d₁ _ ↦ integrable_finsetSum _ fun d₂ _ ↦ (hmon d₁ d₂ _ _).1]
  conv_rhs => rw [A₁.as_sum, A₂.as_sum]
  simp only [map_sum, LinearMap.sum_apply, evalFockPoly_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₁ _ ↦ by
    rw [integral_finsetSum _ fun d₂ _ ↦ (hmon d₁ d₂ _ _).1]
    exact Finset.sum_congr rfl fun d₂ _ ↦ (hmon d₁ d₂ _ _).2

/-- Parity equivariance of `fockWickComp p q` when `p, q` are odd. -/
theorem fockPolyNeg_fockWickComp {n : ℕ}
    {p q : Fin n → MvPolynomial (FockKernelVar n) ℂ}
    (hp : ∀ i, fockPolyNeg (p i) = -p i) (hq : ∀ i, fockPolyNeg (q i) = -q i)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) :
    fockPolyNeg (fockWickComp p q A₁ A₂) = fockWickComp p q (fockPolyNeg A₁) (fockPolyNeg A₂) := by
  refine evalFockPoly_eq_iff.mp fun z w ↦ ?_
  rw [evalFockPoly_fockPolyNeg, ← (integrable_and_integral_fockWickComp p q A₁ A₂ (-z) (-w)).2,
    ← (integrable_and_integral_fockWickComp p q _ _ z w).2, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [evalFockPoly_fockPolyNeg]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hp' : evalFockPoly (p i) (-z) (-w) = -evalFockPoly (p i) z w := by
    rw [← evalFockPoly_fockPolyNeg, hp, evalFockPoly_neg]
  have hq' : evalFockPoly (q i) (-z) (-w) = -evalFockPoly (q i) z w := by
    rw [← evalFockPoly_fockPolyNeg, hq, evalFockPoly_neg]
  rw [Pi.neg_apply, map_neg, hp', hq']; congr 1; ring

private lemma evalFockPoly_indep_right {n : ℕ} {P : MvPolynomial (FockKernelVar n) ℂ}
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) (z w₁ w₂ : Fin n → ℂ) :
    evalFockPoly P z w₁ = evalFockPoly P z w₂ :=
  eval₂Hom_congr' rfl (fun v hv _ ↦ by
    cases v with | z _ | zBar _ => rfl | w i => exact ((hP i).1 hv).elim
                 | wBar i => exact ((hP i).2 hv).elim) rfl

private lemma evalFockPoly_indep_left {n : ℕ} {P : MvPolynomial (FockKernelVar n) ℂ}
    (hP : ∀ i : Fin n, .z i ∉ P.vars ∧ .zBar i ∉ P.vars) (z₁ z₂ w : Fin n → ℂ) :
    evalFockPoly P z₁ w = evalFockPoly P z₂ w :=
  eval₂Hom_congr' rfl (fun v hv _ ↦ by
    cases v with | w _ | wBar _ => rfl | z i => exact ((hP i).1 hv).elim
                 | zBar i => exact ((hP i).2 hv).elim) rfl

/-- Moving a `(z, conj z)`-only factor across the convolution via `fockPolySwap`. -/
theorem fockWickComp_mul_swap_left {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ)
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) :
    fockWickComp p q (A₁ * fockPolySwap P) A₂ = fockWickComp p q A₁ (P * A₂) :=
  evalFockPoly_eq_iff.mp fun z w ↦ by
    rw [← (integrable_and_integral_fockWickComp p q _ _ z w).2,
      ← (integrable_and_integral_fockWickComp p q _ _ z w).2]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [evalFockPoly_mul, evalFockPoly_fockPolySwap, evalFockPoly_mul,
        evalFockPoly_indep_right hP u z w]; ring)

/-- Pulling a `(z, conj z)`-only factor out on the left of `fockWickComp`. -/
theorem fockWickComp_mul_left {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ)
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) :
    fockWickComp p q (P * A₁) A₂ = P * fockWickComp p q A₁ A₂ :=
  evalFockPoly_eq_iff.mp fun z w ↦ by
    rw [evalFockPoly_mul, ← (integrable_and_integral_fockWickComp p q _ _ z w).2,
      ← (integrable_and_integral_fockWickComp p q _ _ z w).2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [evalFockPoly_mul, evalFockPoly_indep_right hP z u w]; ring)

/-- Pulling a `(w, conj w)`-only factor out on the right of `fockWickComp`. -/
theorem fockWickComp_mul_right {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (A₁ A₂ Q : MvPolynomial (FockKernelVar n) ℂ)
    (hQ : ∀ i : Fin n, .z i ∉ Q.vars ∧ .zBar i ∉ Q.vars) :
    fockWickComp p q A₁ (A₂ * Q) = fockWickComp p q A₁ A₂ * Q :=
  evalFockPoly_eq_iff.mp fun z w ↦ by
    rw [evalFockPoly_mul, ← (integrable_and_integral_fockWickComp p q _ _ z w).2,
      ← (integrable_and_integral_fockWickComp p q _ _ z w).2, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [evalFockPoly_mul, evalFockPoly_indep_left hQ u z w]; ring)

/-- Coordinate-wise linear Wick contraction when coordinate `k` is absent from `A₁` and `A₂`. -/
theorem fockWickComp_mul_X_indep {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) (k : Fin n)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockWickComp p q A₁ (A₂ * X (.z k)) = fockWickComp p q A₁ A₂ * p k ∧
      fockWickComp p q A₁ (A₂ * X (.zBar k)) = fockWickComp p q A₁ A₂ * q k := by
  have hstep : ∀ (v : FockKernelVar n) (res : MvPolynomial (FockKernelVar n) ℂ),
      (v = .z k ∧ res = p k) ∨ (v = .zBar k ∧ res = q k) →
      fockWickComp p q A₁ (A₂ * X v) = fockWickComp p q A₁ A₂ * res := by
    intro v res hv
    conv_lhs => rw [A₁.as_sum, A₂.as_sum, Finset.sum_mul]
    conv_rhs => rw [A₁.as_sum, A₂.as_sum]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    have h0 : ∀ {P : MvPolynomial (FockKernelVar n) ℂ} {d},
        d ∈ P.support → ∀ {u}, u ∉ P.vars → d u = 0 := fun {_ _} hd {_} hu ↦ by
      by_contra h
      exact hu ((mem_vars_iff_mem_support _).mpr ⟨_, hd, Finsupp.mem_support_iff.mpr h⟩)
    have hw1 := h0 hd₁ h₁.1; have hwb1 := h0 hd₁ h₁.2
    have hz2 := h0 hd₂ h₂.1; have hzb2 := h0 hd₂ h₂.2
    let d₂' : FockKernelVar n →₀ ℕ := d₂ + Finsupp.single v 1
    rw [show monomial d₂ (A₂.coeff d₂) * X v = monomial d₂' (A₂.coeff d₂) by
      rw [X, monomial_mul_monomial, mul_one],
      fockWickComp_monomial, fockWickComp_monomial, fockWickCompMonomial, fockWickCompMonomial]
    have hW : (∏ i : Fin n, X (.w i) ^ d₂' (.w i) * X (.wBar i) ^ d₂' (.wBar i) :
        MvPolynomial (FockKernelVar n) ℂ) =
        ∏ i : Fin n, X (.w i) ^ d₂ (.w i) * X (.wBar i) ^ d₂ (.wBar i) :=
      Finset.prod_congr rfl fun i _ ↦ by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [d₂']
    have hP : (∏ i : Fin n, wickPoly1D (p i) (q i) (d₁ (.w i) + d₂' (.z i))
        (d₁ (.wBar i) + d₂' (.zBar i))) =
        (∏ i : Fin n, wickPoly1D (p i) (q i) (d₁ (.w i) + d₂ (.z i))
          (d₁ (.wBar i) + d₂ (.zBar i))) * res := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hprod : (∏ i ∈ Finset.univ.erase k,
            wickPoly1D (p i) (q i) (d₁ (.w i) + d₂' (.z i)) (d₁ (.wBar i) + d₂' (.zBar i))) =
          ∏ i ∈ Finset.univ.erase k,
            wickPoly1D (p i) (q i) (d₁ (.w i) + d₂ (.z i)) (d₁ (.wBar i) + d₂ (.zBar i)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [d₂', Finsupp.single_eq_of_ne, hik]
      rw [hprod]
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [d₂', hw1, hwb1, hz2, hzb2] <;> ring
    rw [hW, hP]; ring
  exact ⟨hstep (.z k) (p k) (.inl ⟨rfl, rfl⟩), hstep (.zBar k) (q k) (.inr ⟨rfl, rfl⟩)⟩

/-- Single-coordinate monomial contraction `fockWickComp p q 1 (z_i ^ a * conj z_i ^ b)`. -/
theorem fockWickComp_one_single {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (i : Fin n) (a b : ℕ) :
    fockWickComp p q 1 (X (.z i) ^ a * X (.zBar i) ^ b) = wickPoly1D (p i) (q i) a b := by
  let d : FockKernelVar n →₀ ℕ := Finsupp.single (.z i) a + Finsupp.single (.zBar i) b
  rw [show (1 : MvPolynomial (FockKernelVar n) ℂ) = monomial 0 1 from rfl,
    show (X (.z i) ^ a * X (.zBar i) ^ b : MvPolynomial (FockKernelVar n) ℂ) = monomial d 1 by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one],
    fockWickComp_monomial, fockWickCompMonomial]
  simp only [mul_one, map_one, one_mul, FunLike.coe_zero, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, zero_add]
  have hW : (∏ k : Fin n, X (.w k) ^ d (.w k) * X (.wBar k) ^ d (.wBar k) :
      MvPolynomial (FockKernelVar n) ℂ) = 1 := Finset.prod_eq_one fun k _ ↦ by simp [d]
  rw [hW, one_mul, Finset.prod_eq_single i (fun k _ hki ↦ by simp [d, Finsupp.single_eq_of_ne, hki])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [d]

/-- Unit contraction `fockWickComp p q 1 1 = 1`. -/
theorem fockWickComp_one_one {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ) :
    fockWickComp p q 1 1 = 1 := by
  rw [show (1 : MvPolynomial (FockKernelVar n) ℂ) = monomial 0 1 from rfl,
    fockWickComp_monomial, fockWickCompMonomial]; simp

/-- Degree-1 holomorphic contraction `fockWickComp p q 1 (X (.z i)) = p i`. -/
theorem fockWickComp_one_X_z {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (i : Fin n) : fockWickComp p q 1 (X (.z i)) = p i := by
  simpa using fockWickComp_one_single p q i 1 0

/-- Degree-1 antiholomorphic contraction `fockWickComp p q 1 (X (.zBar i)) = q i`. -/
theorem fockWickComp_one_X_zBar {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (i : Fin n) : fockWickComp p q 1 (X (.zBar i)) = q i := by
  simpa using fockWickComp_one_single p q i 0 1

/-- Quadratic holomorphic contraction `fockWickComp p q 1 (X (.z i) * X (.z j)) = p i * p j`. -/
theorem fockWickComp_one_X_z_mul_X_z {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    (i j : Fin n) : fockWickComp p q 1 (X (.z i) * X (.z j)) = p i * p j := by
  by_cases hij : i = j
  · subst hij; simpa [sq] using fockWickComp_one_single p q i 2 0
  · rw [(fockWickComp_mul_X_indep p q 1 (X (.z i)) j (by simp) (by simp [Ne.symm hij])).1,
      fockWickComp_one_X_z]

/-- Quadratic antiholomorphic contraction `fockWickComp p q 1 (X (.zBar i) * X (.zBar j))`. -/
theorem fockWickComp_one_X_zBar_mul_X_zBar {n : ℕ}
    (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ) (i j : Fin n) :
    fockWickComp p q 1 (X (.zBar i) * X (.zBar j)) = q i * q j := by
  by_cases hij : i = j
  · subst hij; simpa [sq] using fockWickComp_one_single p q i 0 2
  · rw [(fockWickComp_mul_X_indep p q 1 (X (.zBar i)) j (by simp) (by simp [Ne.symm hij])).2,
      fockWickComp_one_X_zBar]

/-- Quadratic mixed Wick contraction `fockWickComp p q 1 (X (.z i) * X (.zBar j))`. -/
theorem fockWickComp_one_X_z_mul_X_zBar {n : ℕ}
    (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ) (i j : Fin n) :
    fockWickComp p q 1 (X (.z i) * X (.zBar j)) =
      (if i = j then C (Real.pi : ℂ)⁻¹ else 0) + p i * q j := by
  by_cases hij : i = j
  · subst hij; simpa [add_comm] using fockWickComp_one_single p q i 1 1
  · rw [ite_eq_right hij, zero_add,
      (fockWickComp_mul_X_indep p q 1 (X (.z i)) j (by simp) (by simp [Ne.symm hij])).2,
      fockWickComp_one_X_z]

/-- Reproducing difference identity for `(wBar i - zBar i) * (wBar j - zBar j)` under
`fockWickComp p q`. -/
theorem fockWickComp_sub_zBar_one {n : ℕ} (p q : Fin n → MvPolynomial (FockKernelVar n) ℂ)
    {i j : Fin n} (hi : q i = X (.wBar i)) (hj : q j = X (.wBar j)) :
    fockWickComp p q ((X (.wBar i) - X (.zBar i)) * (X (.wBar j) - X (.zBar j))) 1 =
      (X (.wBar i) - X (.zBar i)) * (X (.wBar j) - X (.zBar j)) := by
  have h1 : ∀ r : Fin n,
      .w r ∉ (X (.zBar i) * X (.zBar j) : MvPolynomial (FockKernelVar n) ℂ).vars ∧
      .wBar r ∉ (X (.zBar i) * X (.zBar j) : MvPolynomial (FockKernelVar n) ℂ).vars := fun r ↦
    ⟨fun h ↦ by rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h <;> simp at h,
     fun h ↦ by rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h <;> simp at h⟩
  have hsw : ∀ k : Fin n, fockWickComp p q (fockPolySwap (X (.zBar k))) 1 = q k := fun k ↦ by
    rw [← one_mul (fockPolySwap (X (.zBar k))), fockWickComp_mul_swap_left p q 1 1 _ (by simp),
      mul_one, fockWickComp_one_X_zBar]
  have hexp : ((X (.wBar i) - X (.zBar i)) * (X (.wBar j) - X (.zBar j)) :
      MvPolynomial (FockKernelVar n) ℂ) =
      (1 * fockPolySwap (X (.zBar i) * X (.zBar j))) - (X (.zBar j) * fockPolySwap (X (.zBar i))) -
      (X (.zBar i) * fockPolySwap (X (.zBar j))) + (X (.zBar i) * X (.zBar j)) * 1 := by simp; ring
  have hlast : fockWickComp p q ((X (.zBar i) * X (.zBar j)) * 1) 1 =
      X (.zBar i) * X (.zBar j) := by
    rw [fockWickComp_mul_left p q 1 1 _ h1, fockWickComp_one_one, mul_one]
  conv_lhs => rw [hexp]
  rw [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, map_sub,
    LinearMap.sub_apply, hlast, fockWickComp_mul_swap_left p q 1 1 _ h1, mul_one,
    fockWickComp_one_X_zBar_mul_X_zBar, hi, hj,
    fockWickComp_mul_left p q _ 1 (X (.zBar j)) (by simp), hsw i, hi,
    fockWickComp_mul_left p q _ 1 (X (.zBar i)) (by simp), hsw j, hj]; ring

end Complex
