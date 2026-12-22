module

public import PaperLib.NumericalAnalysis.Approximation.BezierSubdivision.Bivariate
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernstein Calculus: Derivatives and Product Closure

Bernstein derivative difference operators, binomial product convolutions, differentiation rules,
analytic regularity, and product closure identities for univariate Bézier curves and bivariate
tensor-product Bézier patches:

- **Difference and convolution operators**: `PaperLib.Bezier.diffCtrl`,
  `PaperLib.Bezier.diffCtrlFst`, `PaperLib.Bezier.diffCtrlSnd`, `PaperLib.Bezier.prodCtrl`,
  `PaperLib.Bezier.convPatch`, and `PaperLib.Bezier.prodPatch`, with `_def` /
  `@[simp, grind =] _apply` APIs and linear-map commutation (`PaperLib.Bezier.map_diffCtrl`,
  `PaperLib.Bezier.map_diffCtrlFst`, `PaperLib.Bezier.map_diffCtrlSnd`,
  `PaperLib.Bezier.map_prodCtrl`, `PaperLib.Bezier.map_prodPatch`).
- **Differentiation and regularity**: univariate derivative identities
  (`PaperLib.Bezier.hasDerivAt_curve_zero`, `PaperLib.Bezier.hasDerivAt_curve`), bivariate partial
  and Fréchet derivatives (`PaperLib.Bezier.hasDerivAt_patch_fst`,
  `PaperLib.Bezier.hasDerivAt_patch_snd`, `PaperLib.Bezier.hasFDerivAt_patch`), and analytic
  regularity (`PaperLib.Bezier.contDiff_curve`, `PaperLib.Bezier.contDiff_patch`).
- **Product closure**: the Bernstein basis multiplication formula
  (`PaperLib.Bezier.bernsteinPolynomial_eval_mul`) and univariate/bivariate product closure
  (`PaperLib.Bezier.curve_smul_curve_eq`, `PaperLib.Bezier.curve_mul_curve_eq`,
  `PaperLib.Bezier.convPatch_eval_eq`, `PaperLib.Bezier.patch_smul_patch_eq`,
  `PaperLib.Bezier.patch_mul_patch_eq`).

## Main definitions

- `PaperLib.Bezier.diffCtrl`, `PaperLib.Bezier.diffCtrlFst`, `PaperLib.Bezier.diffCtrlSnd`
- `PaperLib.Bezier.prodCtrl`, `PaperLib.Bezier.convPatch`, `PaperLib.Bezier.prodPatch`

## Main results

- `PaperLib.Bezier.map_diffCtrl`, `PaperLib.Bezier.map_diffCtrlFst`,
  `PaperLib.Bezier.map_diffCtrlSnd`, `PaperLib.Bezier.map_prodCtrl`,
  `PaperLib.Bezier.map_prodPatch`
- `PaperLib.Bezier.hasDerivAt_curve_zero`, `PaperLib.Bezier.hasDerivAt_curve`,
  `PaperLib.Bezier.contDiff_curve`, `PaperLib.Bezier.hasDerivAt_patch_fst`,
  `PaperLib.Bezier.hasDerivAt_patch_snd`, `PaperLib.Bezier.hasFDerivAt_patch`,
  `PaperLib.Bezier.contDiff_patch`
- `PaperLib.Bezier.bernsteinPolynomial_eval_mul`, `PaperLib.Bezier.curve_smul_curve_eq`,
  `PaperLib.Bezier.curve_mul_curve_eq`, `PaperLib.Bezier.convPatch_eval_eq`,
  `PaperLib.Bezier.patch_smul_patch_eq`, `PaperLib.Bezier.patch_mul_patch_eq`

## References

- R. T. Farouki and V. T. Rajan, *On the numerical condition of polynomials in Bernstein form*,
  Computer Aided Geometric Design **4** (1987), 191–216. DOI: `10.1016/0167-8396(87)90012-4`.
- R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*, Computer Aided
  Geometric Design **29** (2012), 379–419. DOI: `10.1016/j.cagd.2012.03.001`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  1978. DOI: `10.1007/978-1-4612-6333-3`.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer, 1993. DOI: `10.1007/978-3-662-02888-9`.
* Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin Li, Ye Ji, et al., *Bijectivity analysis of
  rational T-spline surfaces via Bernstein representations*, arXiv:2608.09838 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Bezier

section DifferenceOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Univariate Bernstein derivative control tuple
$(\Delta c)_r = (m + 1)(c_{r+1} - c_r)$ for `c : Fin (m + 2) → E`. -/
noncomputable def diffCtrl {m : ℕ} (c : Fin (m + 2) → E) (r : Fin (m + 1)) : E :=
  ((m + 1 : ℕ) : ℝ) • (c r.succ - c r.castSucc)

/-- Definitional unfolding of `PaperLib.Bezier.diffCtrl`. -/
theorem diffCtrl_def {m : ℕ} (c : Fin (m + 2) → E) :
    diffCtrl c = fun r ↦ ((m + 1 : ℕ) : ℝ) • (c r.succ - c r.castSucc) := by rfl

@[simp, grind =]
theorem diffCtrl_apply {m : ℕ} (c : Fin (m + 2) → E) (r : Fin (m + 1)) :
    diffCtrl c r = ((m + 1 : ℕ) : ℝ) • (c r.succ - c r.castSucc) := by rfl

/-- Linear maps commute with `PaperLib.Bezier.diffCtrl`. -/
theorem map_diffCtrl {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) {m : ℕ}
    (c : Fin (m + 2) → E) (r : Fin (m + 1)) :
    f (diffCtrl c r) = diffCtrl (f ∘ c) r := by
  simp only [diffCtrl_apply, map_smul, map_sub, Function.comp_apply]

/-- First-variable Bernstein partial derivative control net
$(\Delta_1 C)_{i,j} = (p + 1)(C_{i+1,j} - C_{i,j})$ for $C \in E^{(p+2)\times(q+1)}$. -/
noncomputable def diffCtrlFst {p q : ℕ} (C : Fin (p + 2) → Fin (q + 1) → E)
    (i : Fin (p + 1)) (j : Fin (q + 1)) : E :=
  ((p + 1 : ℕ) : ℝ) • (C i.succ j - C i.castSucc j)

/-- Definitional unfolding of `PaperLib.Bezier.diffCtrlFst`. -/
theorem diffCtrlFst_def {p q : ℕ} (C : Fin (p + 2) → Fin (q + 1) → E) :
    diffCtrlFst C = fun i j ↦ ((p + 1 : ℕ) : ℝ) • (C i.succ j - C i.castSucc j) := by rfl

@[simp, grind =]
theorem diffCtrlFst_apply {p q : ℕ} (C : Fin (p + 2) → Fin (q + 1) → E)
    (i : Fin (p + 1)) (j : Fin (q + 1)) :
    diffCtrlFst C i j = ((p + 1 : ℕ) : ℝ) • (C i.succ j - C i.castSucc j) := by rfl

/-- Linear maps commute with `PaperLib.Bezier.diffCtrlFst`. -/
theorem map_diffCtrlFst {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) {p q : ℕ}
    (C : Fin (p + 2) → Fin (q + 1) → E) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    f (diffCtrlFst C i j) = diffCtrlFst (fun r s ↦ f (C r s)) i j := by
  simp only [diffCtrlFst_apply, map_smul, map_sub]

/-- Second-variable Bernstein partial derivative control net
$(\Delta_2 C)_{i,j} = (q + 1)(C_{i,j+1} - C_{i,j})$ for $C \in E^{(p+1)\times(q+2)}$. -/
noncomputable def diffCtrlSnd {p q : ℕ} (C : Fin (p + 1) → Fin (q + 2) → E)
    (i : Fin (p + 1)) (j : Fin (q + 1)) : E :=
  ((q + 1 : ℕ) : ℝ) • (C i j.succ - C i j.castSucc)

/-- Definitional unfolding of `PaperLib.Bezier.diffCtrlSnd`. -/
theorem diffCtrlSnd_def {p q : ℕ} (C : Fin (p + 1) → Fin (q + 2) → E) :
    diffCtrlSnd C = fun i j ↦ ((q + 1 : ℕ) : ℝ) • (C i j.succ - C i j.castSucc) := by rfl

@[simp, grind =]
theorem diffCtrlSnd_apply {p q : ℕ} (C : Fin (p + 1) → Fin (q + 2) → E)
    (i : Fin (p + 1)) (j : Fin (q + 1)) :
    diffCtrlSnd C i j = ((q + 1 : ℕ) : ℝ) • (C i j.succ - C i j.castSucc) := by rfl

/-- Linear maps commute with `PaperLib.Bezier.diffCtrlSnd`. -/
theorem map_diffCtrlSnd {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) {p q : ℕ}
    (C : Fin (p + 1) → Fin (q + 2) → E) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    f (diffCtrlSnd C i j) = diffCtrlSnd (fun r s ↦ f (C r s)) i j := by
  simp only [diffCtrlSnd_apply, map_smul, map_sub]

end DifferenceOperators

section ConvolutionOperators

/-- Univariate Bernstein product control tuple
$(a \star c)_r = \sum_{i + k = r} \frac{\binom{n}{i}\binom{m}{k}}{\binom{n+m}{r}} a_i c_k$. -/
noncomputable def prodCtrl {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (a : Fin (n + 1) → ℝ) (c : Fin (m + 1) → E) (r : Fin (n + m + 1)) : E :=
  ((Nat.choose (n + m) r.val : ℝ)⁻¹) • ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
    if i.val + k.val = r.val then ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ) • (a i • c k)
    else 0

/-- Definitional unfolding of `PaperLib.Bezier.prodCtrl`. -/
theorem prodCtrl_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (a : Fin (n + 1) → ℝ) (c : Fin (m + 1) → E) :
    prodCtrl a c = fun r ↦ ((Nat.choose (n + m) r.val : ℝ)⁻¹) •
      ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
        if i.val + k.val = r.val then
          ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ) • (a i • c k)
        else 0 := by
  rfl

@[simp, grind =]
theorem prodCtrl_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (a : Fin (n + 1) → ℝ) (c : Fin (m + 1) → E) (r : Fin (n + m + 1)) :
    prodCtrl a c r = ((Nat.choose (n + m) r.val : ℝ)⁻¹) •
      ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
        if i.val + k.val = r.val then
          ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ) • (a i • c k)
        else 0 := by
  rfl

/-- Linear maps commute with `PaperLib.Bezier.prodCtrl`. -/
theorem map_prodCtrl {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) {n m : ℕ} (a : Fin (n + 1) → ℝ) (c : Fin (m + 1) → E)
    (r : Fin (n + m + 1)) :
    f (prodCtrl a c r) = prodCtrl a (f ∘ c) r := by
  rw [prodCtrl_apply, prodCtrl_apply, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : i.val + k.val = r.val <;> simp [h]

/-- General bilinear Bernstein convolution control net $U \star_\Phi V$ for an
$\mathbb{R}$-bilinear map $\Phi : E_1 \to E_2 \to E_3$. -/
noncomputable def convPatch {E₁ E₂ E₃ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    [AddCommMonoid E₃] [Module ℝ E₁] [Module ℝ E₂] [Module ℝ E₃] (Φ : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] E₃)
    {p₁ p₂ q₁ q₂ : ℕ} (U : Fin (p₁ + 1) → Fin (q₁ + 1) → E₁)
    (V : Fin (p₂ + 1) → Fin (q₂ + 1) → E₂) (r : Fin (p₁ + p₂ + 1)) (s : Fin (q₁ + q₂ + 1)) :
    E₃ :=
  ((Nat.choose (p₁ + p₂) r.val : ℝ)⁻¹ * (Nat.choose (q₁ + q₂) s.val : ℝ)⁻¹) •
    ∑ i : Fin (p₁ + 1), ∑ k : Fin (p₂ + 1), ∑ j : Fin (q₁ + 1), ∑ l : Fin (q₂ + 1),
      if i.val + k.val = r.val ∧ j.val + l.val = s.val then
        ((Nat.choose p₁ i.val * Nat.choose p₂ k.val *
            (Nat.choose q₁ j.val * Nat.choose q₂ l.val) : ℕ) : ℝ) •
          Φ (U i j) (V k l)
      else 0

/-- Definitional unfolding of `PaperLib.Bezier.convPatch`. -/
theorem convPatch_def {E₁ E₂ E₃ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    [AddCommMonoid E₃] [Module ℝ E₁] [Module ℝ E₂] [Module ℝ E₃] (Φ : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] E₃)
    {p₁ p₂ q₁ q₂ : ℕ} (U : Fin (p₁ + 1) → Fin (q₁ + 1) → E₁)
    (V : Fin (p₂ + 1) → Fin (q₂ + 1) → E₂) :
    convPatch Φ U V = fun r s ↦
      ((Nat.choose (p₁ + p₂) r.val : ℝ)⁻¹ * (Nat.choose (q₁ + q₂) s.val : ℝ)⁻¹) •
        ∑ i : Fin (p₁ + 1), ∑ k : Fin (p₂ + 1), ∑ j : Fin (q₁ + 1), ∑ l : Fin (q₂ + 1),
          if i.val + k.val = r.val ∧ j.val + l.val = s.val then
            ((Nat.choose p₁ i.val * Nat.choose p₂ k.val *
                (Nat.choose q₁ j.val * Nat.choose q₂ l.val) : ℕ) : ℝ) •
              Φ (U i j) (V k l)
          else 0 := by
  rfl

@[simp, grind =]
theorem convPatch_apply {E₁ E₂ E₃ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    [AddCommMonoid E₃] [Module ℝ E₁] [Module ℝ E₂] [Module ℝ E₃] (Φ : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] E₃)
    {p₁ p₂ q₁ q₂ : ℕ} (U : Fin (p₁ + 1) → Fin (q₁ + 1) → E₁)
    (V : Fin (p₂ + 1) → Fin (q₂ + 1) → E₂) (r : Fin (p₁ + p₂ + 1)) (s : Fin (q₁ + q₂ + 1)) :
    convPatch Φ U V r s =
      ((Nat.choose (p₁ + p₂) r.val : ℝ)⁻¹ * (Nat.choose (q₁ + q₂) s.val : ℝ)⁻¹) •
        ∑ i : Fin (p₁ + 1), ∑ k : Fin (p₂ + 1), ∑ j : Fin (q₁ + 1), ∑ l : Fin (q₂ + 1),
          if i.val + k.val = r.val ∧ j.val + l.val = s.val then
            ((Nat.choose p₁ i.val * Nat.choose p₂ k.val *
                (Nat.choose q₁ j.val * Nat.choose q₂ l.val) : ℕ) : ℝ) •
              Φ (U i j) (V k l)
          else 0 := by
  rfl

/-- Bivariate Bernstein product control net $A \star C$ obtained by specializing
`PaperLib.Bezier.convPatch` to scalar multiplication. -/
noncomputable def prodPatch {E : Type*} [AddCommMonoid E] [Module ℝ E] {p₁ p₂ q₁ q₂ : ℕ}
    (A : Fin (p₁ + 1) → Fin (q₁ + 1) → ℝ) (C : Fin (p₂ + 1) → Fin (q₂ + 1) → E)
    (r : Fin (p₁ + p₂ + 1)) (s : Fin (q₁ + q₂ + 1)) : E :=
  convPatch (LinearMap.lsmul ℝ E) A C r s

/-- Definitional unfolding of `PaperLib.Bezier.prodPatch`. -/
theorem prodPatch_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {p₁ p₂ q₁ q₂ : ℕ}
    (A : Fin (p₁ + 1) → Fin (q₁ + 1) → ℝ) (C : Fin (p₂ + 1) → Fin (q₂ + 1) → E) :
    prodPatch A C = convPatch (LinearMap.lsmul ℝ E) A C := by rfl

@[simp, grind =]
theorem prodPatch_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {p₁ p₂ q₁ q₂ : ℕ}
    (A : Fin (p₁ + 1) → Fin (q₁ + 1) → ℝ) (C : Fin (p₂ + 1) → Fin (q₂ + 1) → E)
    (r : Fin (p₁ + p₂ + 1)) (s : Fin (q₁ + q₂ + 1)) :
    prodPatch A C r s = convPatch (LinearMap.lsmul ℝ E) A C r s := by rfl

/-- Linear maps commute with `PaperLib.Bezier.prodPatch`. -/
theorem map_prodPatch {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) {p₁ p₂ q₁ q₂ : ℕ} (A : Fin (p₁ + 1) → Fin (q₁ + 1) → ℝ)
    (C : Fin (p₂ + 1) → Fin (q₂ + 1) → E) (r : Fin (p₁ + p₂ + 1)) (s : Fin (q₁ + q₂ + 1)) :
    f (prodPatch A C r s) = prodPatch A (fun k l ↦ f (C k l)) r s := by
  rw [prodPatch_apply, prodPatch_apply, convPatch_apply, convPatch_apply, map_smul]
  refine congrArg _ ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : i.val + k.val = r.val ∧ j.val + l.val = s.val <;> simp [h]

end ConvolutionOperators

section Differentiation

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_bernstein_derivative_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} (c : Fin (m + 2) → F) (t : ℝ) :
    ∑ r : Fin (m + 2),
        (Polynomial.derivative (bernsteinPolynomial ℝ (m + 1) r.val)).eval t • c r =
      curve (diffCtrl c) t := by
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  rw [Fin.sum_univ_succ]
  have h0 :
      (Polynomial.derivative (bernsteinPolynomial ℝ (m + 1) (0 : Fin (m + 2)).val)).eval t • c 0 =
        -(N * (bernsteinPolynomial ℝ m 0).eval t) • c 0 := by
    simp only [Fin.val_zero, bernsteinPolynomial.derivative_zero, Nat.add_one_sub_one,
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast, neg_mul, N]
  have hsucc :
      (∑ j : Fin (m + 1),
        (Polynomial.derivative
          (bernsteinPolynomial ℝ (m + 1) j.succ.val)).eval t • c j.succ) =
        (∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m j.val).eval t) • c j.succ) -
          (∑ j : Fin (m + 1),
            (N * (bernsteinPolynomial ℝ m (j.val + 1)).eval t) • c j.succ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, bernsteinPolynomial.derivative_succ, Nat.add_one_sub_one,
      Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_sub, mul_sub, sub_smul, N]
  have hcast :
      (N * (bernsteinPolynomial ℝ m 0).eval t) • c 0 +
          ∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m (j.val + 1)).eval t) • c j.succ =
        ∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m j.val).eval t) • c j.castSucc := by
    have hsplit :
        (∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m (j.val + 1)).eval t) • c j.succ) =
          ∑ k : Fin m, (N * (bernsteinPolynomial ℝ m (k.val + 1)).eval t) • c k.castSucc.succ := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (N * (bernsteinPolynomial ℝ m ((Fin.last m).val + 1)).eval t) •
            c (Fin.last m).succ = 0 := by
        rw [Fin.val_last, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m),
          Polynomial.eval_zero, mul_zero, zero_smul]
      rw [hlast, add_zero]
      rfl
    rw [hsplit]
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.castSucc_zero, Fin.val_succ, Fin.castSucc_succ]
  rw [h0, hsucc]
  calc
    -(N * (bernsteinPolynomial ℝ m 0).eval t) • c 0 +
        ((∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m j.val).eval t) • c j.succ) -
          ∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m (j.val + 1)).eval t) • c j.succ)
      = (∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m j.val).eval t) • c j.succ) -
          ((N * (bernsteinPolynomial ℝ m 0).eval t) • c 0 +
            ∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m (j.val + 1)).eval t) • c j.succ) := by
        rw [neg_smul]; abel
    _ = (∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m j.val).eval t) • c j.succ) -
          ∑ j : Fin (m + 1), (N * (bernsteinPolynomial ℝ m j.val).eval t) • c j.castSucc := by
        rw [hcast]
    _ = ∑ j : Fin (m + 1),
          (bernsteinPolynomial ℝ m j.val).eval t • (N • (c j.succ - c j.castSucc)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_sub, mul_comm N, smul_smul]
    _ = curve (diffCtrl c) t := by
        rw [curve_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [diffCtrl_apply]

private lemma contDiff_bernsteinPolynomial (m r : ℕ) :
    ContDiff ℝ ω (fun t : ℝ ↦ (bernsteinPolynomial ℝ m r).eval t) := by
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
    (bernsteinPolynomial ℝ m r).contDiff_aeval (R := ℝ) (𝕜 := ℝ) ω

/-- Degree-$0$ univariate Bézier curves are constant with derivative $0$. -/
theorem hasDerivAt_curve_zero (c : Fin 1 → E) (t : ℝ) :
    HasDerivAt (curve c) 0 t := by
  have hconst : curve c = fun _ ↦ c 0 := funext fun s ↦ by
    have hc : c = fun _ ↦ c 0 := funext fun i ↦ congrArg c (Fin.eq_zero i)
    rw [hc, curve_const]
  rw [hconst]
  exact hasDerivAt_const t (c 0)

/-- Differentiation of a univariate Bézier curve:
$\frac{d}{dt}\mathcal{P}_c(t) = \mathcal{P}_{\Delta c}(t)$. -/
theorem hasDerivAt_curve {m : ℕ} (c : Fin (m + 2) → E) (t : ℝ) :
    HasDerivAt (curve c) (curve (diffCtrl c) t) t := by
  rw [curve_def, ← sum_bernstein_derivative_smul c t]
  exact HasDerivAt.fun_sum fun r _ ↦
    ((bernsteinPolynomial ℝ (m + 1) r.val).hasDerivAt t).smul_const (c r)

/-- Analytic regularity ($C^\omega$) of every univariate Bézier curve. -/
theorem contDiff_curve {m : ℕ} (c : Fin (m + 1) → E) :
    ContDiff ℝ ω (curve c) := by
  rw [curve_def]
  exact ContDiff.sum fun r _ ↦ (contDiff_bernsteinPolynomial m r.val).smul contDiff_const

private lemma curve_diffCtrlFst_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {p q : ℕ}
    (C : Fin (p + 2) → Fin (q + 1) → F) (i : Fin (p + 1)) (η : ℝ) :
    diffCtrl (fun r ↦ curve (C r) η) i = curve (diffCtrlFst C i) η := by
  rw [diffCtrl_apply, curve_apply, curve_apply, curve_apply, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diffCtrlFst_apply, ← smul_sub, smul_comm]

private lemma curve_diffCtrlSnd_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {p q : ℕ}
    (C : Fin (p + 1) → Fin (q + 2) → F) (j : Fin (q + 1)) (ξ : ℝ) :
    diffCtrl (fun s ↦ curve (fun r ↦ C r s) ξ) j = curve (fun r ↦ diffCtrlSnd C r j) ξ := by
  rw [diffCtrl_apply, curve_apply, curve_apply, curve_apply, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffCtrlSnd_apply, ← smul_sub, smul_comm]

/-- First partial derivative of a bivariate Bézier patch:
$\partial_\xi \mathcal{S}_C(\xi, \eta) = \mathcal{S}_{\Delta_1 C}(\xi, \eta)$. -/
theorem hasDerivAt_patch_fst {p q : ℕ} (C : Fin (p + 2) → Fin (q + 1) → E) (ξ η : ℝ) :
    HasDerivAt (fun x ↦ patch C x η) (patch (diffCtrlFst C) ξ η) ξ := by
  have hfun : (fun x ↦ patch C x η) = curve (fun r ↦ curve (C r) η) :=
    funext fun x ↦ patch_eq_curve_curve C x η
  have hderiv : curve (diffCtrl (fun r ↦ curve (C r) η)) ξ = patch (diffCtrlFst C) ξ η := by
    rw [patch_eq_curve_curve]
    refine congrArg (fun g ↦ curve g ξ) (funext fun i ↦ curve_diffCtrlFst_eq C i η)
  rw [hfun, ← hderiv]
  exact hasDerivAt_curve (fun r ↦ curve (C r) η) ξ

/-- Second partial derivative of a bivariate Bézier patch:
$\partial_\eta \mathcal{S}_C(\xi, \eta) = \mathcal{S}_{\Delta_2 C}(\xi, \eta)$. -/
theorem hasDerivAt_patch_snd {p q : ℕ} (C : Fin (p + 1) → Fin (q + 2) → E) (ξ η : ℝ) :
    HasDerivAt (fun y ↦ patch C ξ y) (patch (diffCtrlSnd C) ξ η) η := by
  have hfun : (fun y ↦ patch C ξ y) = curve (fun s ↦ curve (fun r ↦ C r s) ξ) :=
    funext fun y ↦ patch_eq_curve_transpose C ξ y
  have hderiv : curve (diffCtrl (fun s ↦ curve (fun r ↦ C r s) ξ)) η =
      patch (diffCtrlSnd C) ξ η := by
    rw [patch_eq_curve_transpose]
    refine congrArg (fun g ↦ curve g η) (funext fun j ↦ curve_diffCtrlSnd_eq C j ξ)
  rw [hfun, ← hderiv]
  exact hasDerivAt_curve (fun s ↦ curve (fun r ↦ C r s) ξ) η

/-- Total Fréchet derivative of a bivariate Bézier patch on $\mathbb{R} \times \mathbb{R}$:
$D\mathcal{S}_C(\xi, \eta)(h_1, h_2) =
h_1 \mathcal{S}_{\Delta_1 C}(\xi, \eta) + h_2 \mathcal{S}_{\Delta_2 C}(\xi, \eta)$. -/
theorem hasFDerivAt_patch {p q : ℕ} (C : Fin (p + 2) → Fin (q + 2) → E) (ξ η : ℝ) :
    HasFDerivAt (Function.uncurry (patch C))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (patch (diffCtrlFst C) ξ η) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (patch (diffCtrlSnd C) ξ η))
      (ξ, η) := by
  let L : (ℝ × ℝ) →L[ℝ] E :=
    ∑ r : Fin (p + 2), ∑ s : Fin (q + 2),
      ((bernsteinPolynomial ℝ (p + 1) r.val).eval ξ •
          ((bernsteinPolynomial ℝ (q + 1) s.val).derivative.eval η •
            ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (bernsteinPolynomial ℝ (q + 1) s.val).eval η •
          ((bernsteinPolynomial ℝ (p + 1) r.val).derivative.eval ξ •
            ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight (C r s)
  have hhas : HasFDerivAt (Function.uncurry (patch C)) L (ξ, η) := by
    have hfun : Function.uncurry (patch C) = fun z : ℝ × ℝ ↦
        ∑ r : Fin (p + 2), ∑ s : Fin (q + 2),
          ((bernsteinPolynomial ℝ (p + 1) r.val).eval z.1 *
            (bernsteinPolynomial ℝ (q + 1) s.val).eval z.2) • C r s := by
      ext z
      exact patch_apply C z.1 z.2
    rw [hfun]
    refine HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun s _ ↦ ?_
    have hsmul (f : (ℝ × ℝ) →L[ℝ] ℝ) (c : ℝ) :
        ((1 : ℝ →L[ℝ] ℝ).smulRight c).comp f = c • f :=
      ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
    have hr : HasFDerivAt (fun z : ℝ × ℝ ↦ (bernsteinPolynomial ℝ (p + 1) r.val).eval z.1)
        ((bernsteinPolynomial ℝ (p + 1) r.val).derivative.eval ξ •
          ContinuousLinearMap.fst ℝ ℝ ℝ) (ξ, η) := by
      rw [← hsmul]
      exact ((bernsteinPolynomial ℝ (p + 1) r.val).hasFDerivAt ξ).comp (ξ, η)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hs : HasFDerivAt (fun z : ℝ × ℝ ↦ (bernsteinPolynomial ℝ (q + 1) s.val).eval z.2)
        ((bernsteinPolynomial ℝ (q + 1) s.val).derivative.eval η •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
      rw [← hsmul]
      exact ((bernsteinPolynomial ℝ (q + 1) s.val).hasFDerivAt η).comp (ξ, η)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (hr.mul hs).smul_const (C r s)
  have hL : L = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (patch (diffCtrlFst C) ξ η) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (patch (diffCtrlSnd C) ξ η) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 :
        (∑ r : Fin (p + 2), ∑ s : Fin (q + 2),
          ((bernsteinPolynomial ℝ (q + 1) s.val).eval η *
            ((bernsteinPolynomial ℝ (p + 1) r.val).derivative.eval ξ * v.1)) • C r s) =
          v.1 • patch (diffCtrlFst C) ξ η := by
      have hs1 :
          (∑ r : Fin (p + 2), ∑ s : Fin (q + 2),
              ((bernsteinPolynomial ℝ (q + 1) s.val).eval η *
                ((bernsteinPolynomial ℝ (p + 1) r.val).derivative.eval ξ * v.1)) • C r s) =
            v.1 • ∑ r : Fin (p + 2),
              (bernsteinPolynomial ℝ (p + 1) r.val).derivative.eval ξ • curve (C r) η := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [curve_apply, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [smul_smul, smul_smul]
        exact congrArg (· • C r s) (by ring)
      rw [hs1, sum_bernstein_derivative_smul, patch_eq_curve_curve]
      congr 2
      ext i
      exact curve_diffCtrlFst_eq C i η
    have h2 :
        (∑ r : Fin (p + 2), ∑ s : Fin (q + 2),
          ((bernsteinPolynomial ℝ (p + 1) r.val).eval ξ *
            ((bernsteinPolynomial ℝ (q + 1) s.val).derivative.eval η * v.2)) • C r s) =
          v.2 • patch (diffCtrlSnd C) ξ η := by
      rw [Finset.sum_comm]
      have hs2 :
          (∑ s : Fin (q + 2), ∑ r : Fin (p + 2),
              ((bernsteinPolynomial ℝ (p + 1) r.val).eval ξ *
                ((bernsteinPolynomial ℝ (q + 1) s.val).derivative.eval η * v.2)) • C r s) =
            v.2 • ∑ s : Fin (q + 2),
              (bernsteinPolynomial ℝ (q + 1) s.val).derivative.eval η •
                curve (fun r ↦ C r s) ξ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [curve_apply, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_smul, smul_smul]
        exact congrArg (· • C r s) (by ring)
      rw [hs2, sum_bernstein_derivative_smul, patch_eq_curve_transpose]
      congr 2
      ext j
      exact curve_diffCtrlSnd_eq C j ξ
    simp only [L, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, add_smul,
      Finset.sum_add_distrib]
    rw [h2, h1, add_comm]
  rwa [← hL]

/-- Analytic regularity ($C^\omega$) of every bivariate Bézier patch on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_patch {p q : ℕ} (C : Fin (p + 1) → Fin (q + 1) → E) :
    ContDiff ℝ ω (Function.uncurry (patch C)) := by
  change ContDiff ℝ ω fun z : ℝ × ℝ ↦ patch C z.1 z.2
  simp_rw [patch_apply]
  refine ContDiff.sum fun r _ ↦ ContDiff.sum fun s _ ↦ ContDiff.smul ?_ contDiff_const
  exact ((contDiff_bernsteinPolynomial p r.val).comp contDiff_fst).mul
    ((contDiff_bernsteinPolynomial q s.val).comp contDiff_snd)

end Differentiation

section ProductClosure

private lemma sum_ite_add_eq {E : Type*} [AddCommMonoid E] {n m : ℕ}
    (i : Fin (n + 1)) (k : Fin (m + 1)) (f : Fin (n + m + 1) → E) :
    (∑ r : Fin (n + m + 1), if i.val + k.val = r.val then f r else 0) =
      f ⟨i.val + k.val, by omega⟩ := by
  have hite :
      (fun r : Fin (n + m + 1) ↦ if i.val + k.val = r.val then f r else 0) =
        fun r ↦ if r = ⟨i.val + k.val, by omega⟩ then f r else 0 := by
    ext r
    simp [Fin.ext_iff, eq_comm]
  rw [hite, Finset.sum_ite_eq']
  simp

/-- Bernstein basis multiplication identity:
$B_i^n(t) B_k^m(t) = \frac{\binom{n}{i}\binom{m}{k}}{\binom{n+m}{i+k}} B_{i+k}^{n+m}(t)$
for $i \le n$ and $k \le m$. -/
theorem bernsteinPolynomial_eval_mul {n m i k : ℕ} (hi : i ≤ n) (hk : k ≤ m) (t : ℝ) :
    (bernsteinPolynomial ℝ n i).eval t * (bernsteinPolynomial ℝ m k).eval t =
      ((Nat.choose n i * Nat.choose m k : ℕ) : ℝ) /
        ((Nat.choose (n + m) (i + k) : ℕ) : ℝ) *
        (bernsteinPolynomial ℝ (n + m) (i + k)).eval t := by
  have hpos : ((Nat.choose (n + m) (i + k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.add_le_add hi hk)).ne'
  have hexp : n - i + (m - k) = n + m - (i + k) := by omega
  rw [bernsteinPolynomial, bernsteinPolynomial, bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Nat.cast_mul]
  rw [← hexp, pow_add t, pow_add (1 - t)]
  field_simp [hpos]

private lemma sum_bernstein_conv_1d {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (g : Fin (n + 1) → Fin (m + 1) → E) (t : ℝ) :
    (∑ r : Fin (n + m + 1), (bernsteinPolynomial ℝ (n + m) r.val).eval t •
        (((Nat.choose (n + m) r.val : ℝ)⁻¹) • ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
          if i.val + k.val = r.val then
            ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ) • g i k
          else 0)) =
      ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
        ((bernsteinPolynomial ℝ n i.val).eval t *
          (bernsteinPolynomial ℝ m k.val).eval t) • g i k := by
  calc
    (∑ r : Fin (n + m + 1), (bernsteinPolynomial ℝ (n + m) r.val).eval t •
        (((Nat.choose (n + m) r.val : ℝ)⁻¹) • ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
          if i.val + k.val = r.val then
            ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ) • g i k
          else 0))
      = ∑ r : Fin (n + m + 1), ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
          if i.val + k.val = r.val then
            ((bernsteinPolynomial ℝ (n + m) r.val).eval t *
              ((Nat.choose (n + m) r.val : ℝ)⁻¹ *
                ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ))) • g i k
          else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : i.val + k.val = r.val
        · simp [h, smul_smul, mul_assoc]
        · simp [h]
    _ = ∑ i : Fin (n + 1), ∑ k : Fin (m + 1), ∑ r : Fin (n + m + 1),
          if i.val + k.val = r.val then
            ((bernsteinPolynomial ℝ (n + m) r.val).eval t *
              ((Nat.choose (n + m) r.val : ℝ)⁻¹ *
                ((Nat.choose n i.val * Nat.choose m k.val : ℕ) : ℝ))) • g i k
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
          ((bernsteinPolynomial ℝ n i.val).eval t *
            (bernsteinPolynomial ℝ m k.val).eval t) • g i k := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_ite_add_eq i k,
          bernsteinPolynomial_eval_mul (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt) t]
        congr 1
        dsimp only
        rw [div_eq_mul_inv]
        ring

/-- Univariate Bernstein product closure for scalar-vector products:
$\mathcal{P}_a(t) \cdot \mathcal{P}_c(t) = \mathcal{P}_{a \star c}(t)$. -/
theorem curve_smul_curve_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (a : Fin (n + 1) → ℝ) (c : Fin (m + 1) → E) (t : ℝ) :
    curve a t • curve c t = curve (prodCtrl a c) t := by
  rw [curve_apply, curve_apply, curve_apply]
  simp_rw [prodCtrl_apply]
  rw [sum_bernstein_conv_1d (fun i k ↦ a i • c k) t]
  simp_rw [smul_eq_mul, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Univariate scalar Bernstein product closure:
$\mathcal{P}_a(t) \mathcal{P}_b(t) = \mathcal{P}_{a \star b}(t)$. -/
theorem curve_mul_curve_eq {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ) (t : ℝ) :
    curve a t * curve b t = curve (prodCtrl a b) t := by
  rw [← smul_eq_mul, curve_smul_curve_eq]

/-- Bilinear bivariate Bernstein product closure:
$\Phi(\mathcal{S}_U(\xi, \eta), \mathcal{S}_V(\xi, \eta)) =
\mathcal{S}_{U \star_\Phi V}(\xi, \eta)$. -/
theorem convPatch_eval_eq {E₁ E₂ E₃ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    [AddCommMonoid E₃] [Module ℝ E₁] [Module ℝ E₂] [Module ℝ E₃] (Φ : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] E₃)
    {p₁ p₂ q₁ q₂ : ℕ} (U : Fin (p₁ + 1) → Fin (q₁ + 1) → E₁)
    (V : Fin (p₂ + 1) → Fin (q₂ + 1) → E₂) (ξ η : ℝ) :
    Φ (patch U ξ η) (patch V ξ η) = patch (convPatch Φ U V) ξ η := by
  symm
  calc
    patch (convPatch Φ U V) ξ η
      = ∑ r : Fin (p₁ + p₂ + 1), (bernsteinPolynomial ℝ (p₁ + p₂) r.val).eval ξ •
          ((Nat.choose (p₁ + p₂) r.val : ℝ)⁻¹ • ∑ i : Fin (p₁ + 1), ∑ k : Fin (p₂ + 1),
            if i.val + k.val = r.val then
              ((Nat.choose p₁ i.val * Nat.choose p₂ k.val : ℕ) : ℝ) •
                ∑ j : Fin (q₁ + 1), ∑ l : Fin (q₂ + 1),
                  ((bernsteinPolynomial ℝ q₁ j.val).eval η *
                    (bernsteinPolynomial ℝ q₂ l.val).eval η) • Φ (U i j) (V k l)
            else 0) := by
        rw [patch_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hs1 :
            (∑ s : Fin (q₁ + q₂ + 1),
                ((bernsteinPolynomial ℝ (p₁ + p₂) r.val).eval ξ *
                  (bernsteinPolynomial ℝ (q₁ + q₂) s.val).eval η) • convPatch Φ U V r s) =
              ∑ s : Fin (q₁ + q₂ + 1), ∑ i : Fin (p₁ + 1), ∑ k : Fin (p₂ + 1),
                if i.val + k.val = r.val then
                  ((bernsteinPolynomial ℝ (p₁ + p₂) r.val).eval ξ *
                    (Nat.choose (p₁ + p₂) r.val : ℝ)⁻¹ *
                    ((Nat.choose p₁ i.val * Nat.choose p₂ k.val : ℕ) : ℝ)) •
                    ((bernsteinPolynomial ℝ (q₁ + q₂) s.val).eval η •
                      ((Nat.choose (q₁ + q₂) s.val : ℝ)⁻¹ •
                        ∑ j : Fin (q₁ + 1), ∑ l : Fin (q₂ + 1),
                          if j.val + l.val = s.val then
                            ((Nat.choose q₁ j.val * Nat.choose q₂ l.val : ℕ) : ℝ) •
                              Φ (U i j) (V k l)
                          else 0))
                else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [convPatch_apply, smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hik : i.val + k.val = r.val
          · simp only [hik, true_and, ↓reduceIte, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            by_cases hjl : j.val + l.val = s.val
            · simp only [hjl, ↓reduceIte, smul_smul, Nat.cast_mul]
              congr 1
              ring
            · simp [hjl]
          · simp [hik]
        rw [hs1, Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
          Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hik : i.val + k.val = r.val
        · simp only [hik, ↓reduceIte, ← Finset.smul_sum]
          rw [sum_bernstein_conv_1d (fun j l ↦ Φ (U i j) (V k l)) η, smul_smul, smul_smul]
        · simp [hik]
    _ = ∑ i : Fin (p₁ + 1), ∑ k : Fin (p₂ + 1),
          ((bernsteinPolynomial ℝ p₁ i.val).eval ξ *
            (bernsteinPolynomial ℝ p₂ k.val).eval ξ) •
            ∑ j : Fin (q₁ + 1), ∑ l : Fin (q₂ + 1),
              ((bernsteinPolynomial ℝ q₁ j.val).eval η *
                (bernsteinPolynomial ℝ q₂ l.val).eval η) • Φ (U i j) (V k l) :=
        sum_bernstein_conv_1d _ ξ
    _ = Φ (patch U ξ η) (patch V ξ η) := by
        have hleft :
            Φ (patch U ξ η) =
              ∑ i : Fin (p₁ + 1), ∑ j : Fin (q₁ + 1),
                ((bernsteinPolynomial ℝ p₁ i.val).eval ξ *
                  (bernsteinPolynomial ℝ q₁ j.val).eval η) • Φ (U i j) := by
          rw [patch_apply]; simp_rw [map_sum, map_smul]
        rw [hleft, patch_apply]
        simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring

/-- Bivariate Bernstein product closure for scalar-vector products:
$\mathcal{S}_A(\xi, \eta) \cdot \mathcal{S}_C(\xi, \eta) =
\mathcal{S}_{A \star C}(\xi, \eta)$. -/
theorem patch_smul_patch_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {p₁ p₂ q₁ q₂ : ℕ}
    (A : Fin (p₁ + 1) → Fin (q₁ + 1) → ℝ) (C : Fin (p₂ + 1) → Fin (q₂ + 1) → E) (ξ η : ℝ) :
    patch A ξ η • patch C ξ η = patch (prodPatch A C) ξ η := by
  rw [prodPatch_def, ← convPatch_eval_eq (LinearMap.lsmul ℝ E) A C ξ η, LinearMap.lsmul_apply]

/-- Bivariate scalar Bernstein product closure:
$\mathcal{S}_A(\xi, \eta) \mathcal{S}_B(\xi, \eta) = \mathcal{S}_{A \star B}(\xi, \eta)$. -/
theorem patch_mul_patch_eq {p₁ p₂ q₁ q₂ : ℕ} (A : Fin (p₁ + 1) → Fin (q₁ + 1) → ℝ)
    (B : Fin (p₂ + 1) → Fin (q₂ + 1) → ℝ) (ξ η : ℝ) :
    patch A ξ η * patch B ξ η = patch (prodPatch A B) ξ η := by
  rw [← smul_eq_mul, patch_smul_patch_eq]

end ProductClosure

end PaperLib.Bezier
