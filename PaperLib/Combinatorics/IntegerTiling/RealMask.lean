module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Combinatorics.IntegerTiling.Cuboid
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Real Mask Polynomials, Exact-GCD Step Functions, and the Real Cyclotomic Cuboid Test

This module develops real-valued mask polynomials, real cyclic convolution, exact-$\gcd$ step
functions, Ramanujan-sum Fourier transforms, and the classic cuboid test for cyclotomic
divisibility on $\mathbb{Z}/M\mathbb{Z}$:

1. **Real mask polynomials, indicator weights, and real cyclic convolution**:
   `ZMod.realMaskPoly`, `ZMod.setRealWeight`, `ZMod.realConv`, and `ZMod.inducedRealWeight`,
   together with coefficient extraction, injectivity, linearity, associativity/commutativity of
   real convolution, and congruence modulo $X^N - 1$ under pushforward along $N \mid M$.
2. **Discrete Fourier transform and cyclotomic divisibility bridges**:
   evaluation of `realMaskPoly M f` at `stdAddChar (-ξ)` as `𝓕 (Complex.ofReal ∘ f) ξ`, the
   convolution product identity `ZMod.dft_realConv_apply`, characterization of `realConv f g = 1`,
   bijection between `gcdStratum M (M / m)` and `primitiveRoots m ℂ`, equivalence of
   `Polynomial.cyclotomic m ℝ ∣ realMaskPoly M f` with DFT vanishing on `gcdStratum M (M / m)`,
   and integral-to-real cyclotomic divisibility transfer for `setRealWeight A`.
3. **Exact-$\gcd$ step functions, step-closed sets, and Ramanujan DFT**:
   `ZMod.IsStepClosed`, `ZMod.IsStepFun`, `ZMod.stepSubmodule`, the Ramanujan-sum evaluation
   `ZMod.dft_gcdStratum_eq_ramanujanSum` and its Möbius divisor expansion, reality and step
   invariance of `ZMod.dft` on step functions (`ZMod.isStepFun_dft`, `ZMod.dftReal`), and the
   unit-group averaging operator `ZMod.unitAverage`.
4. **Classic cuboids and the real cyclotomic cuboid test**:
   `ZMod.ClassicCuboid`, `ZMod.realCuboidEval`, the Fourier-convolution proof of the real cuboid
   criterion `ZMod.cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid`, and concrete positive and
   negative witnesses on the nontrivial ring `ZMod 6`.

## Main declarations

* `ZMod.realMaskPoly`, `ZMod.setRealWeight`, `ZMod.realConv`, `ZMod.inducedRealWeight`:
  real mask polynomials, subset indicator weights, real cyclic convolution, and modular
  pushforward weights.
* `ZMod.aeval_stdAddChar_neg_realMaskPoly`, `ZMod.dft_realConv_apply`, `ZMod.realConv_eq_one_iff`,
  `ZMod.isPrimitiveRoot_stdAddChar_neg_of_mem_gcdStratum`,
  `ZMod.exists_mem_gcdStratum_stdAddChar_neg_eq`,
  `ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero`,
  `ZMod.cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff`,
  `ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd`: DFT and cyclotomic divisibility bridges.
* `ZMod.IsStepClosed`, `ZMod.IsStepFun`, `ZMod.stepSubmodule`,
  `ZMod.dft_gcdStratum_eq_ramanujanSum`, `ZMod.dft_gcdStratum_eq_sum_moebius`,
  `ZMod.isStepFun_dft`, `ZMod.im_dft_eq_zero_of_isStepFun`, `ZMod.dftReal`,
  `ZMod.dft_of_isStepFun_eq_ofReal_dftReal`, `ZMod.unitAverage`: step-closed sets, step
  functions, Ramanujan DFT, and unit averaging.
* `ZMod.ClassicCuboid`, `ZMod.realCuboidEval`,
  `ZMod.cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid`,
  `ZMod.exists_realMaskPoly_cyclotomic_dvd_and_ne_zero_zmod_six`,
  `ZMod.exists_realCuboidEval_ne_zero_and_not_cyclotomic_dvd_zmod_six`,
  `ZMod.exists_isStepFun_and_not_isStepFun_zmod_six`: classic cuboids, the real cyclotomic
  cuboid test, and concrete nontrivial witnesses on `ZMod 6`.

## References

* Gergely Kiss, Itay Londner, Máté Matolcsi, Gábor Somlai, *Functional tilings and the
  Coven-Meyerowitz tiling conditions*, arXiv:2411.03854 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial
open scoped ArithmeticFunction.Moebius

namespace ZMod

private lemma monic_map_dvd_map_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {P Q : R[X]} (hP : P.Monic) :
    P.map φ ∣ Q.map φ ↔ P ∣ Q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hP.map φ), ← Polynomial.map_modByMonic φ hP,
    ← Polynomial.map_zero φ, (Polynomial.map_injective φ hφ).eq_iff,
    Polynomial.modByMonic_eq_zero_iff_dvd hP]

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_real {N a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (X ^ N - 1 : Polynomial ℝ) ∣ (X : Polynomial ℝ) ^ a - X ^ b := by
  have hmod : a % N = b % N := by simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
  have hdiv : ∀ m : ℕ, (X ^ N - 1 : Polynomial ℝ) ∣ (X : Polynomial ℝ) ^ m - X ^ (m % N) :=
    fun m ↦ by
      conv_rhs => arg 1; rw [← Nat.div_add_mod m N, pow_add, pow_mul]
      rw [show ((X : Polynomial ℝ) ^ N) ^ (m / N) * X ^ (m % N) - X ^ (m % N) =
        (((X : Polynomial ℝ) ^ N) ^ (m / N) - 1 ^ (m / N)) * X ^ (m % N) by rw [one_pow]; ring]
      exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow ((X : Polynomial ℝ) ^ N) 1 (m / N)) _
  have h1 := hdiv a
  rw [hmod] at h1
  simpa using dvd_sub h1 (hdiv b)

/-! ### Real Mask Polynomials, Indicator Weights, and Real Cyclic Convolution -/

section RealMaskPoly

variable {M : ℕ}

/-- The real mask polynomial $F(X) = \sum_{z \in \mathbb{Z}/M\mathbb{Z}} f(z) X^{\mathrm{val}(z)}
\in \mathbb{R}[X]$ of a real-valued function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def realMaskPoly (M : ℕ) [NeZero M] (f : ZMod M → ℝ) : Polynomial ℝ :=
  ∑ z : ZMod M, Polynomial.monomial z.val (f z)

/-- Function-level definitional formula for `ZMod.realMaskPoly`. -/
theorem realMaskPoly_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    realMaskPoly M f = ∑ z : ZMod M, Polynomial.monomial z.val (f z) := by rfl

/-- Coefficient extraction formula for `ZMod.realMaskPoly`. -/
@[simp, grind =]
theorem coeff_realMaskPoly [NeZero M] (f : ZMod M → ℝ) (k : ℕ) :
    (realMaskPoly M f).coeff k = if k < M then f (k : ZMod M) else 0 := by
  rw [realMaskPoly_def, finsetSum_coeff]
  simp_rw [coeff_monomial_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k : ZMod M)]
    · rw [val_natCast_of_lt hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro x _ hxk
      exact ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ natCast_zmod_val x).symm hxk
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ val_lt x) hk

/-- For $k < M$, the $k$-th coefficient of `realMaskPoly M f` is $f(k \bmod M)$. -/
theorem coeff_realMaskPoly_of_lt [NeZero M] (f : ZMod M → ℝ) {k : ℕ} (hk : k < M) :
    (realMaskPoly M f).coeff k = f (k : ZMod M) := by
  rw [coeff_realMaskPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- For $k \ge M$, the $k$-th coefficient of `realMaskPoly M f` is $0$. -/
theorem coeff_realMaskPoly_of_le [NeZero M] (f : ZMod M → ℝ) {k : ℕ} (hk : M ≤ k) :
    (realMaskPoly M f).coeff k = 0 := by
  rw [coeff_realMaskPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)]

/-- The `z.val`-th coefficient of `realMaskPoly M f` equals `f z`. -/
@[grind =]
theorem coeff_realMaskPoly_val [NeZero M] (f : ZMod M → ℝ) (z : ZMod M) :
    (realMaskPoly M f).coeff z.val = f z := by
  rw [coeff_realMaskPoly_of_lt f (val_lt z), natCast_zmod_val]

/-- `realMaskPoly M` is injective on functions $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$. -/
theorem realMaskPoly_injective [NeZero M] : Function.Injective (realMaskPoly M) :=
  fun f₁ f₂ h ↦ by
    ext z
    rw [← coeff_realMaskPoly_val f₁ z, ← coeff_realMaskPoly_val f₂ z, h]

/-- Equality of real mask polynomials is equivalent to equality of the underlying functions. -/
@[simp, grind =]
theorem realMaskPoly_eq_iff [NeZero M] {f₁ f₂ : ZMod M → ℝ} :
    realMaskPoly M f₁ = realMaskPoly M f₂ ↔ f₁ = f₂ :=
  realMaskPoly_injective.eq_iff

/-- The real mask polynomial of the zero function is `0`. -/
@[simp, grind =]
theorem realMaskPoly_zero [NeZero M] : realMaskPoly M (0 : ZMod M → ℝ) = 0 := by
  ext k; simp

/-- `realMaskPoly M f` vanishes if and only if `f = 0`. -/
@[simp, grind =]
theorem realMaskPoly_eq_zero_iff [NeZero M] {f : ZMod M → ℝ} :
    realMaskPoly M f = 0 ↔ f = 0 := by
  rw [← realMaskPoly_zero (M := M), realMaskPoly_eq_iff]

/-- Evaluating `realMaskPoly M f` at $1$ sums the values of $f$ over $\mathbb{Z}/M\mathbb{Z}$. -/
@[simp, grind =]
theorem eval_one_realMaskPoly [NeZero M] (f : ZMod M → ℝ) :
    (realMaskPoly M f).eval 1 = ∑ z : ZMod M, f z := by
  simp [realMaskPoly_def, eval_finsetSum]

/-- `realMaskPoly M` preserves pointwise addition. -/
theorem realMaskPoly_add [NeZero M] (f g : ZMod M → ℝ) :
    realMaskPoly M (f + g) = realMaskPoly M f + realMaskPoly M g := by
  ext k
  simp only [coeff_add, coeff_realMaskPoly, Pi.add_apply]
  split_ifs <;> simp

/-- `realMaskPoly M` preserves pointwise negation. -/
theorem realMaskPoly_neg [NeZero M] (f : ZMod M → ℝ) :
    realMaskPoly M (-f) = -realMaskPoly M f := by
  ext k
  simp only [coeff_neg, coeff_realMaskPoly, Pi.neg_apply]
  split_ifs <;> simp

/-- `realMaskPoly M` preserves pointwise subtraction. -/
theorem realMaskPoly_sub [NeZero M] (f g : ZMod M → ℝ) :
    realMaskPoly M (f - g) = realMaskPoly M f - realMaskPoly M g := by
  rw [sub_eq_add_neg, realMaskPoly_add, realMaskPoly_neg, sub_eq_add_neg]

/-- `realMaskPoly M` preserves scalar multiplication by real numbers. -/
theorem realMaskPoly_smul [NeZero M] (c : ℝ) (f : ZMod M → ℝ) :
    realMaskPoly M (c • f) = c • realMaskPoly M f := by
  ext k
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_realMaskPoly, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- When `realMaskPoly M f` is nonzero, its degree is strictly less than $M$. -/
theorem natDegree_realMaskPoly_lt [NeZero M] {f : ZMod M → ℝ} (hf : realMaskPoly M f ≠ 0) :
    (realMaskPoly M f).natDegree < M := by
  by_contra hle
  exact leadingCoeff_ne_zero.mpr hf (coeff_realMaskPoly_of_le f (not_lt.mp hle))

/-- The real $0$-$1$ indicator weight $\mathbf{1}_A : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$
of a finite subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def setRealWeight (A : Finset (ZMod M)) (z : ZMod M) : ℝ :=
  if z ∈ A then 1 else 0

/-- Function-level definitional formula for `ZMod.setRealWeight`. -/
theorem setRealWeight_def (A : Finset (ZMod M)) :
    setRealWeight A = fun z ↦ if z ∈ A then 1 else 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.setRealWeight`. -/
@[simp, grind =]
theorem setRealWeight_apply (A : Finset (ZMod M)) (z : ZMod M) :
    setRealWeight A z = if z ∈ A then 1 else 0 := by rfl

/-- The real indicator weight of the empty set is `0`. -/
@[simp, grind =]
theorem setRealWeight_empty : setRealWeight (∅ : Finset (ZMod M)) = 0 := by
  ext z; simp

/-- `setRealWeight A` is the real cast of the integer indicator weight `setWeight A`. -/
theorem setRealWeight_eq_intCast_setWeight (A : Finset (ZMod M)) (z : ZMod M) :
    setRealWeight A z = (setWeight A z : ℝ) := by
  simp only [setRealWeight_apply, setWeight_apply]
  split_ifs <;> simp

/-- The real mask polynomial of an integer-valued weight is the base change of `maskPoly w`
from $\mathbb{Z}[X]$ to $\mathbb{R}[X]$. -/
theorem realMaskPoly_intCast_weight [NeZero M] (w : ZMod M → ℤ) :
    realMaskPoly M (fun z ↦ (w z : ℝ)) = (maskPoly w).map (algebraMap ℤ ℝ) := by
  ext k
  rw [coeff_realMaskPoly, Polynomial.coeff_map, coeff_maskPoly]
  split_ifs <;> simp

/-- The real mask polynomial of `setRealWeight A` is the base change of `setMaskPoly A`
from $\mathbb{Z}[X]$ to $\mathbb{R}[X]$. -/
theorem realMaskPoly_setRealWeight [NeZero M] (A : Finset (ZMod M)) :
    realMaskPoly M (setRealWeight A) = (setMaskPoly A).map (algebraMap ℤ ℝ) := by
  have h : setRealWeight A = fun z ↦ (setWeight A z : ℝ) :=
    funext (setRealWeight_eq_intCast_setWeight A)
  rw [h, realMaskPoly_intCast_weight, setMaskPoly_eq_maskPoly]

/-- Summing `setRealWeight A` over $\mathbb{Z}/M\mathbb{Z}$ yields $|A|$. -/
@[grind =]
theorem sum_setRealWeight [NeZero M] (A : Finset (ZMod M)) :
    ∑ z : ZMod M, setRealWeight A z = (A.card : ℝ) := by
  simp_rw [setRealWeight_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Real cyclic convolution $(f * g)(z) = \sum_{y \in \mathbb{Z}/M\mathbb{Z}} f(y)\,g(z - y)$
of functions $f, g : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$. -/
def realConv [NeZero M] (f g : ZMod M → ℝ) (z : ZMod M) : ℝ :=
  ∑ y : ZMod M, f y * g (z - y)

/-- Function-level definitional formula for `ZMod.realConv`. -/
theorem realConv_def [NeZero M] (f g : ZMod M → ℝ) :
    realConv f g = fun z ↦ ∑ y : ZMod M, f y * g (z - y) := by rfl

/-- Pointwise evaluation formula for `ZMod.realConv`. -/
@[simp, grind =]
theorem realConv_apply [NeZero M] (f g : ZMod M → ℝ) (z : ZMod M) :
    realConv f g z = ∑ y : ZMod M, f y * g (z - y) := by rfl

/-- Real cyclic convolution on $\mathbb{Z}/M\mathbb{Z}$ is commutative. -/
theorem realConv_comm [NeZero M] (f g : ZMod M → ℝ) :
    realConv f g = realConv g f := by
  ext z
  simp_rw [realConv_apply]
  exact Finset.sum_equiv (Equiv.subLeft z) (by simp) fun y _ ↦ by simp [mul_comm]

/-- Real cyclic convolution on $\mathbb{Z}/M\mathbb{Z}$ is associative. -/
theorem realConv_assoc [NeZero M] (f g h : ZMod M → ℝ) :
    realConv (realConv f g) h = realConv f (realConv g h) := by
  ext z
  simp_rw [realConv_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  symm
  exact Finset.sum_equiv (Equiv.addLeft u) (by simp) fun v _ ↦ by
    simp [add_sub_cancel_left, sub_sub]

/-- Real cyclic convolution with `0` on the left vanishes identically. -/
@[simp]
theorem realConv_zero_left [NeZero M] (g : ZMod M → ℝ) : realConv 0 g = 0 := by
  ext z; simp

/-- Real cyclic convolution with `0` on the right vanishes identically. -/
@[simp]
theorem realConv_zero_right [NeZero M] (f : ZMod M → ℝ) : realConv f 0 = 0 := by
  ext z; simp

/-- The total sum of `realConv f g` factors as $(\sum_y f(y)) (\sum_y g(y))$. -/
theorem sum_realConv [NeZero M] (f g : ZMod M → ℝ) :
    ∑ z : ZMod M, realConv f g z = (∑ y : ZMod M, f y) * (∑ y : ZMod M, g y) := by
  simp_rw [realConv_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_equiv (Equiv.subRight y) (by simp) fun _ _ ↦ rfl

/-- Embedding `realConv f g` into $\mathbb{C}$ agrees with `ZMod.cyclicConv` applied to the
complex-lifted functions. -/
theorem ofReal_comp_realConv_eq_cyclicConv [NeZero M] (f g : ZMod M → ℝ) :
    Complex.ofReal ∘ realConv f g = cyclicConv (Complex.ofReal ∘ f) (Complex.ofReal ∘ g) := by
  ext z
  simp [realConv_apply, cyclicConv_apply]

/-- The induced real weight $f^N : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$ obtained by summing
$f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$ over fibers of reduction modulo $N$. -/
def inducedRealWeight [NeZero M] (N : ℕ) (f : ZMod M → ℝ) (y : ZMod N) : ℝ :=
  ∑ x : ZMod M with (x.val : ZMod N) = y, f x

/-- Function-level definitional formula for `ZMod.inducedRealWeight`. -/
theorem inducedRealWeight_def [NeZero M] (N : ℕ) (f : ZMod M → ℝ) :
    inducedRealWeight N f = fun y ↦ ∑ x : ZMod M with (x.val : ZMod N) = y, f x := by rfl

/-- Pointwise evaluation formula for `ZMod.inducedRealWeight`. -/
@[simp, grind =]
theorem inducedRealWeight_apply [NeZero M] (N : ℕ) (f : ZMod M → ℝ) (y : ZMod N) :
    inducedRealWeight N f y = ∑ x : ZMod M with (x.val : ZMod N) = y, f x := by rfl

/-- When $N \mid M$, `inducedRealWeight N f y` sums $f(x)$ over the `ZMod.castHom` fiber above
$y$. -/
theorem inducedRealWeight_eq_sum_castHom [NeZero M] {N : ℕ} (h : N ∣ M) (f : ZMod M → ℝ)
    (y : ZMod N) :
    inducedRealWeight N f y = ∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y, f x := by
  simp_rw [inducedRealWeight_apply, natCast_val_eq_castHom h]

/-- Induced real weight at the ambient period $M$ coincides with `f`. -/
@[grind =]
theorem inducedRealWeight_self [NeZero M] (f : ZMod M → ℝ) (z : ZMod M) :
    inducedRealWeight M f z = f z := by
  rw [inducedRealWeight_apply]
  have hfilt : (Finset.univ.filter fun x : ZMod M ↦ (x.val : ZMod M) = z) = {z} := by
    ext x
    simp
  rw [hfilt, Finset.sum_singleton]

/-- Pushing forward a real weight modulo $N$ preserves the total sum. -/
@[grind =]
theorem sum_inducedRealWeight [NeZero M] (N : ℕ) [NeZero N] (f : ZMod M → ℝ) :
    ∑ y : ZMod N, inducedRealWeight N f y = ∑ x : ZMod M, f x := by
  simp_rw [inducedRealWeight_apply]
  exact Finset.sum_fiberwise Finset.univ (fun x : ZMod M ↦ (x.val : ZMod N)) f

/-- Reducing real weights modulo $N \mid M$ changes `realMaskPoly` by a multiple of $X^N - 1$. -/
theorem X_pow_sub_one_dvd_realMaskPoly_sub_inducedRealWeight [NeZero M] {N : ℕ} [NeZero N]
    (h : N ∣ M) (f : ZMod M → ℝ) :
    (X ^ N - 1 : Polynomial ℝ) ∣
      realMaskPoly M f - realMaskPoly N (inducedRealWeight N f) := by
  rw [realMaskPoly_def, realMaskPoly_def]
  simp_rw [inducedRealWeight_eq_sum_castHom h, ← C_mul_X_pow_eq_monomial, map_sum,
    Finset.sum_mul]
  have hfiber : (∑ y : ZMod N, ∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y,
        C (f x) * X ^ y.val) =
      ∑ x : ZMod M, C (f x) * X ^ (ZMod.castHom h (ZMod N) x).val := by
    have hcongr : ∀ y : ZMod N,
        (∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y, C (f x) * X ^ y.val) =
          ∑ x : ZMod M with ZMod.castHom h (ZMod N) x = y,
            C (f x) * X ^ (ZMod.castHom h (ZMod N) x).val := fun y ↦
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise Finset.univ (fun x : ZMod M ↦ ZMod.castHom h (ZMod N) x) _
  rw [hfiber, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have hsub : C (f x) * X ^ x.val - C (f x) * X ^ (ZMod.castHom h (ZMod N) x).val =
      C (f x) * (X ^ x.val - X ^ (ZMod.castHom h (ZMod N) x).val) := by ring
  rw [hsub]
  refine dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_X_pow_real ?_) _
  rw [natCast_zmod_val, natCast_val_eq_castHom h]

/-- For $N \mid M$ and $d \mid N$, $\Phi_d(X) \in \mathbb{R}[X]$ divides
`realMaskPoly N (inducedRealWeight N f)` if and only if $\Phi_d(X)$ divides `realMaskPoly M f`. -/
theorem cyclotomic_real_dvd_realMaskPoly_inducedRealWeight_iff [NeZero M] {N d : ℕ} [NeZero N]
    (hNM : N ∣ M) (hdN : d ∣ N) (f : ZMod M → ℝ) :
    Polynomial.cyclotomic d ℝ ∣ realMaskPoly N (inducedRealWeight N f) ↔
      Polynomial.cyclotomic d ℝ ∣ realMaskPoly M f := by
  have hdvd_XN : Polynomial.cyclotomic d ℝ ∣ X ^ N - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℝ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdN, NeZero.ne N⟩)
  have hdiff :
      Polynomial.cyclotomic d ℝ ∣
        realMaskPoly M f - realMaskPoly N (inducedRealWeight N f) :=
    hdvd_XN.trans (X_pow_sub_one_dvd_realMaskPoly_sub_inducedRealWeight hNM f)
  exact ⟨fun h ↦ by simpa using dvd_add hdiff h, fun h ↦ by simpa using dvd_sub h hdiff⟩

end RealMaskPoly

/-! ### Discrete Fourier Transform and Cyclotomic Divisibility Bridges -/

section DFTBridges

variable {M : ℕ} [NeZero M]

/-- Evaluating `realMaskPoly M f` at the root of unity `stdAddChar (-ξ)` recovers the discrete
Fourier transform `𝓕 (Complex.ofReal ∘ f) ξ`. -/
theorem aeval_stdAddChar_neg_realMaskPoly (f : ZMod M → ℝ) (ξ : ZMod M) :
    Polynomial.aeval (stdAddChar (-ξ)) (realMaskPoly M f) =
      𝓕 (Complex.ofReal ∘ f) ξ := by
  rw [realMaskPoly_def, map_sum, dft_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Polynomial.aeval_monomial, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]
  simp [smul_eq_mul, mul_comm, mul_neg]

/-- Convolution theorem for real functions under `ZMod.dft`:
`𝓕 (Complex.ofReal ∘ realConv f g) ξ = 𝓕 (Complex.ofReal ∘ f) ξ * 𝓕 (Complex.ofReal ∘ g) ξ`. -/
theorem dft_realConv_apply (f g : ZMod M → ℝ) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ realConv f g) ξ =
      𝓕 (Complex.ofReal ∘ f) ξ * 𝓕 (Complex.ofReal ∘ g) ξ := by
  rw [ofReal_comp_realConv_eq_cyclicConv, dft_cyclicConv_apply]

private lemma dft_const_one (ξ : ZMod M) :
    𝓕 (fun _ : ZMod M ↦ (1 : ℂ)) ξ = if ξ = 0 then (M : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), dft_apply_zero, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hξ), dft_apply]
    have hmul : ∀ j : ZMod M, stdAddChar (-(j * ξ)) • (1 : ℂ) =
        stdAddChar (j * (-ξ)) := fun j ↦ by
      rw [smul_eq_mul, mul_one, mul_neg]
    simp_rw [hmul]
    rw [AddChar.sum_mulShift (-ξ) (ZMod.isPrimitive_stdAddChar M),
      ite_eq_right_iff.mpr (fun h ↦ absurd (neg_eq_zero.mp h) hξ), Nat.cast_zero]

/-- Real cyclic convolution `realConv f g` equals the constant function `1` if and only if
$(\sum_y f(y)) (\sum_y g(y)) = M$ and at every nonzero frequency $\xi \ne 0$, at least one of
`𝓕 (Complex.ofReal ∘ f) ξ` or `𝓕 (Complex.ofReal ∘ g) ξ` vanishes. -/
theorem realConv_eq_one_iff (f g : ZMod M → ℝ) :
    (realConv f g = fun _ ↦ 1) ↔
      (∑ y : ZMod M, f y) * (∑ y : ZMod M, g y) = (M : ℝ) ∧
        ∀ ξ : ZMod M, ξ ≠ 0 →
          𝓕 (Complex.ofReal ∘ f) ξ = 0 ∨ 𝓕 (Complex.ofReal ∘ g) ξ = 0 := by
  have hfun : (realConv f g = fun _ ↦ (1 : ℝ)) ↔
      (Complex.ofReal ∘ realConv f g = fun _ : ZMod M ↦ (1 : ℂ)) := by
    refine ⟨fun h ↦ funext fun z ↦ ?_,
      fun h ↦ funext fun z ↦ Complex.ofReal_injective (congrFun h z)⟩
    have hz := congrFun h z
    rw [Function.comp_apply, hz, Complex.ofReal_one]
  rw [hfun, ← dft.injective.eq_iff, funext_iff]
  simp_rw [dft_realConv_apply, dft_const_one]
  refine ⟨fun h ↦ ⟨?_, fun ξ hξ ↦ ?_⟩, fun ⟨hzero, hnonzero⟩ ξ ↦ ?_⟩
  · have h0 := h 0
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), dft_apply_zero, dft_apply_zero] at h0
    simp only [Function.comp_apply, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast, Complex.ofReal_inj] at h0
    exact h0
  · have hξ' := h ξ
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hξ), mul_eq_zero] at hξ'
    exact hξ'
  · by_cases hξ : ξ = 0
    · subst hξ
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), dft_apply_zero, dft_apply_zero]
      simp only [Function.comp_apply, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
        ← Complex.ofReal_natCast, Complex.ofReal_inj]
      exact hzero
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hξ), mul_eq_zero]
      exact hnonzero ξ hξ

private lemma stdAddChar_neg_pow_eq_one_iff (ξ : ZMod M) (k : ℕ) :
    (stdAddChar (-ξ)) ^ k = 1 ↔ (M / Nat.gcd ξ.val M) ∣ k := by
  have hg_pos : 0 < Nat.gcd ξ.val M := Nat.gcd_pos_of_pos_right ξ.val (NeZero.pos M)
  have hg_dvd_M : Nat.gcd ξ.val M ∣ M := Nat.gcd_dvd_right ξ.val M
  have hg_dvd_ξ : Nat.gcd ξ.val M ∣ ξ.val := Nat.gcd_dvd_left ξ.val M
  have hcop : Nat.Coprime (M / Nat.gcd ξ.val M) (ξ.val / Nat.gcd ξ.val M) :=
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  rw [← AddChar.map_nsmul_eq_pow, ← (stdAddChar (N := M)).map_zero_eq_one,
    injective_stdAddChar.eq_iff, nsmul_eq_mul, mul_neg, neg_eq_zero]
  have hcast : (k : ZMod M) * ξ = ((k * ξ.val : ℕ) : ZMod M) := by
    conv_lhs => rw [← natCast_zmod_val ξ]
    rw [← Nat.cast_mul]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  conv_lhs =>
    arg 1
    rw [← Nat.mul_div_cancel' hg_dvd_M]
  conv_lhs =>
    arg 2
    rw [← Nat.mul_div_cancel' hg_dvd_ξ]
  rw [mul_left_comm k (Nat.gcd ξ.val M) (ξ.val / Nat.gcd ξ.val M),
    mul_dvd_mul_iff_left hg_pos.ne']
  exact hcop.dvd_mul_right

/-- For $m \mid M$ ($m \ne 0$), `stdAddChar (-ξ)` is a primitive $m$-th root of unity in
$\mathbb{C}$ if and only if $\xi \in H_{M / m}$. -/
theorem isPrimitiveRoot_stdAddChar_neg_iff {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0) (ξ : ZMod M) :
    IsPrimitiveRoot (stdAddChar (-ξ)) m ↔ ξ ∈ gcdStratum M (M / m) := by
  have hg_dvd_M : Nat.gcd ξ.val M ∣ M := Nat.gcd_dvd_right ξ.val M
  have hg_pos : 0 < Nat.gcd ξ.val M := Nat.gcd_pos_of_pos_right ξ.val (NeZero.pos M)
  have hq_pos : 0 < M / Nat.gcd ξ.val M :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hg_dvd_M) hg_pos
  rw [IsPrimitiveRoot.iff (Nat.pos_of_ne_zero hm0), mem_gcdStratum_iff]
  simp only [ne_eq, stdAddChar_neg_pow_eq_one_iff ξ]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hgcd ↦ ?_⟩
  · have hdiv_eq : M / Nat.gcd ξ.val M = m := Nat.le_antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h1)
      (by by_contra hlt; exact h2 _ hq_pos (Nat.lt_of_not_ge hlt) dvd_rfl)
    rw [← hdiv_eq, Nat.div_div_self hg_dvd_M (NeZero.ne M)]
  · rw [hgcd, Nat.div_div_self hm (NeZero.ne M)]
    exact ⟨dvd_rfl, fun l hl0 hlt hdvd ↦ absurd (Nat.le_of_dvd hl0 hdvd) (Nat.not_le_of_gt hlt)⟩

/-- Every element $\xi \in H_{M / m}$ ($m \mid M, m \ne 0$) yields a primitive $m$-th root of
unity `stdAddChar (-ξ)`. -/
theorem isPrimitiveRoot_stdAddChar_neg_of_mem_gcdStratum {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    {ξ : ZMod M} (hξ : ξ ∈ gcdStratum M (M / m)) :
    IsPrimitiveRoot (stdAddChar (-ξ)) m :=
  (isPrimitiveRoot_stdAddChar_neg_iff hm hm0 ξ).mpr hξ

/-- Conversely, every primitive $m$-th root of unity $\zeta \in \mathbb{C}$ ($m \mid M, m \ne 0$)
is realized as `stdAddChar (-ξ)` for some $\xi \in H_{M / m}$. -/
theorem exists_mem_gcdStratum_stdAddChar_neg_eq {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0) {ζ : ℂ}
    (hζ : ζ ∈ primitiveRoots m ℂ) :
    ∃ ξ ∈ gcdStratum M (M / m), stdAddChar (-ξ) = ζ := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hprim : IsPrimitiveRoot ζ m := (mem_primitiveRoots hm_pos).mp hζ
  obtain ⟨i, _, _, hi_eq⟩ := (Complex.isPrimitiveRoot_iff ζ m hm0).mp hprim
  let ξ : ZMod M := -(((i * (M / m) : ℕ) : ZMod M))
  have hneg : -ξ = (((i * (M / m) : ℕ) : ℤ) : ZMod M) := by
    rw [neg_neg, Int.cast_natCast]
  have hq_ne : ((M / m : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hm) hm_pos).ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hM_eq : (M : ℂ) = (m : ℂ) * ((M / m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hm).symm
  have hval : stdAddChar (-ξ) = ζ := by
    rw [hneg, stdAddChar_coe, ← hi_eq, Int.cast_natCast, Nat.cast_mul, hM_eq]
    congr 1
    field_simp
  refine ⟨ξ, ?_, hval⟩
  rw [← isPrimitiveRoot_stdAddChar_neg_iff hm hm0 ξ, hval]
  exact hprim

private lemma cyclotomic_complex_dvd_iff_forall_primitiveRoots {m : ℕ} (hm0 : m ≠ 0)
    (P : Polynomial ℂ) :
    Polynomial.cyclotomic m ℂ ∣ P ↔ ∀ ζ ∈ primitiveRoots m ℂ, P.eval ζ = 0 := by
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm0)]
  refine ⟨fun hdvd ζ hζ ↦ ?_, fun hall ↦ ?_⟩
  · exact Polynomial.dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ hζ).trans hdvd)
  · refine Finset.prod_dvd_of_coprime ?_ fun ζ hζ ↦ Polynomial.dvd_iff_isRoot.mpr (hall ζ hζ)
    intro ζ₁ _ ζ₂ _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- For $m \mid M$ ($m \ne 0$) and $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$,
$\Phi_m(X) \mid \mathrm{realMaskPoly}_M(f)$ in $\mathbb{R}[X]$ if and only if
`𝓕 (Complex.ofReal ∘ f) ξ = 0` for all $\xi \in H_{M / m}$. -/
theorem cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    (f : ZMod M → ℝ) :
    Polynomial.cyclotomic m ℝ ∣ realMaskPoly M f ↔
      ∀ ξ ∈ gcdStratum M (M / m), 𝓕 (Complex.ofReal ∘ f) ξ = 0 := by
  rw [← monic_map_dvd_map_iff (algebraMap ℝ ℂ) Complex.ofReal_injective
      (Polynomial.cyclotomic.monic m ℝ),
    Polynomial.map_cyclotomic m (algebraMap ℝ ℂ),
    cyclotomic_complex_dvd_iff_forall_primitiveRoots hm0]
  simp_rw [Polynomial.eval_map, ← Polynomial.aeval_def]
  refine ⟨fun hall ξ hξ ↦ ?_, fun hall ζ hζ ↦ ?_⟩
  · rw [← aeval_stdAddChar_neg_realMaskPoly]
    exact hall (stdAddChar (-ξ))
      ((mem_primitiveRoots (Nat.pos_of_ne_zero hm0)).mpr
        (isPrimitiveRoot_stdAddChar_neg_of_mem_gcdStratum hm hm0 hξ))
  · obtain ⟨ξ, hξ, rfl⟩ := exists_mem_gcdStratum_stdAddChar_neg_eq hm hm0 hζ
    rw [aeval_stdAddChar_neg_realMaskPoly]
    exact hall ξ hξ

/-- For an integer weight $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$, $\Phi_m(X)$ divides
`realMaskPoly M (fun z ↦ (w z : ℝ))` in $\mathbb{R}[X]$ if and only if $\Phi_m(X)$ divides
`maskPoly w` in $\mathbb{Z}[X]$. -/
theorem cyclotomic_real_dvd_realMaskPoly_intCast_iff {m : ℕ} (w : ZMod M → ℤ) :
    Polynomial.cyclotomic m ℝ ∣ realMaskPoly M (fun z ↦ (w z : ℝ)) ↔
      Polynomial.cyclotomic m ℤ ∣ maskPoly w := by
  rw [realMaskPoly_intCast_weight, ← Polynomial.map_cyclotomic m (algebraMap ℤ ℝ),
    monic_map_dvd_map_iff (algebraMap ℤ ℝ) Int.cast_injective (Polynomial.cyclotomic.monic m ℤ)]

/-- For a finite subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$, $\Phi_m(X)$ divides
`realMaskPoly M (setRealWeight A)` in $\mathbb{R}[X]$ if and only if $\Phi_m(X)$ divides
`setMaskPoly A` in $\mathbb{Z}[X]$. -/
theorem cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff {m : ℕ} (A : Finset (ZMod M)) :
    Polynomial.cyclotomic m ℝ ∣ realMaskPoly M (setRealWeight A) ↔
      Polynomial.cyclotomic m ℤ ∣ setMaskPoly A := by
  rw [realMaskPoly_setRealWeight, ← Polynomial.map_cyclotomic m (algebraMap ℤ ℝ),
    monic_map_dvd_map_iff (algebraMap ℤ ℝ) Int.cast_injective (Polynomial.cyclotomic.monic m ℤ)]

/-- For $m \mid M$ ($m \ne 0$) and $\xi \in H_{M / m}$, the single Fourier coefficient
`𝓕 (Complex.ofReal ∘ setRealWeight A) ξ` vanishes if and only if $\Phi_m(X) \mid A(X)$ in
$\mathbb{Z}[X]$. -/
theorem dft_setRealWeight_eq_zero_iff_cyclotomic_dvd {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    (A : Finset (ZMod M)) {ξ : ZMod M} (hξ : ξ ∈ gcdStratum M (M / m)) :
    𝓕 (Complex.ofReal ∘ setRealWeight A) ξ = 0 ↔
      Polynomial.cyclotomic m ℤ ∣ setMaskPoly A := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hprim : IsPrimitiveRoot (stdAddChar (-ξ)) m :=
    isPrimitiveRoot_stdAddChar_neg_of_mem_gcdStratum hm hm0 hξ
  rw [← aeval_stdAddChar_neg_realMaskPoly, realMaskPoly_setRealWeight,
    Polynomial.aeval_map_algebraMap, Polynomial.cyclotomic_eq_minpoly hprim hm_pos]
  exact ⟨fun h ↦ minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hm_pos) h,
    fun ⟨Q, hQ⟩ ↦ by rw [hQ, map_mul, minpoly.aeval, zero_mul]⟩

end DFTBridges

/-! ### Exact-GCD Step Functions, Step-Closed Sets, and Ramanujan DFT -/

section StepFunctionsAndRamanujanDFT

private lemma gcd_unit_mul_val {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) (x : ZMod M) :
    Nat.gcd ((u : ZMod M) * x).val M = Nat.gcd x.val M := by
  have hcop : Nat.Coprime (u : ZMod M).val M := by
    rw [← ZMod.isUnit_iff_coprime, natCast_zmod_val]
    exact u.isUnit
  rw [ZMod.val_mul, ← Nat.gcd_rec M ((u : ZMod M).val * x.val), Nat.gcd_comm]
  exact hcop.gcd_mul_left_cancel x.val

private lemma exists_unit_mul_eq_of_gcd_val_eq {M : ℕ} [NeZero M] {x y : ZMod M}
    (hgcd : Nat.gcd x.val M = Nat.gcd y.val M) :
    ∃ u : (ZMod M)ˣ, (u : ZMod M) * x = y := by
  set g := Nat.gcd x.val M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.val (NeZero.pos M)
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right x.val M
  have hg_dvd_x : g ∣ x.val := Nat.gcd_dvd_left x.val M
  have hg_dvd_y : g ∣ y.val := hgcd ▸ Nat.gcd_dvd_left y.val M
  set M' := M / g
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hg_dvd_M) hg_pos
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have hM'_dvd : M' ∣ M := Nat.div_dvd_of_dvd hg_dvd_M
  set x' := x.val / g
  set y' := y.val / g
  have hx'_cop : x'.Coprime M' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hy'_cop : y'.Coprime M' := by
    simpa [g, hgcd, x', y', M'] using Nat.coprime_div_gcd_div_gcd
      (Nat.gcd_pos_of_pos_right y.val (NeZero.pos M))
  let w : (ZMod M')ˣ := ZMod.unitOfCoprime y' hy'_cop * (ZMod.unitOfCoprime x' hx'_cop)⁻¹
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hM'_dvd w
  refine ⟨u, ?_⟩
  have hw_mul : (w : ZMod M') * (x' : ZMod M') = (y' : ZMod M') := by
    dsimp [w]
    rw [mul_assoc, ← ZMod.coe_unitOfCoprime x' hx'_cop, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, mul_one]
  have hu_cast : ((u : ZMod M).val : ZMod M') = (w : ZMod M') := by
    have hval := congrArg Units.val hu
    rw [ZMod.unitsMap_val] at hval
    simpa [natCast_val_eq_castHom hM'_dvd] using hval
  have hmod_M' : (((((u : ZMod M).val : ℤ) * (x' : ℤ) - (y' : ℤ)) : ℤ) : ZMod M') = 0 := by
    push_cast
    rw [hu_cast, hw_mul, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M').mp hmod_M'
  have hmod_M : (((((u : ZMod M).val : ℤ) * (x.val : ℤ) - (y.val : ℤ)) : ℤ) : ZMod M) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨q, ?_⟩
    have hx_eq : (x.val : ℤ) = (g : ℤ) * (x' : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_x).symm
    have hy_eq : (y.val : ℤ) = (g : ℤ) * (y' : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_y).symm
    have hM_eq : (M : ℤ) = (g : ℤ) * (M' : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_M).symm
    calc ((u : ZMod M).val : ℤ) * (x.val : ℤ) - (y.val : ℤ)
        = (g : ℤ) * (((u : ZMod M).val : ℤ) * (x' : ℤ) - (y' : ℤ)) := by
            rw [hx_eq, hy_eq]; ring
      _ = (g : ℤ) * ((M' : ℤ) * q) := by rw [hq]
      _ = (M : ℤ) * q := by rw [hM_eq, mul_assoc]
  push_cast at hmod_M
  rw [natCast_zmod_val, natCast_zmod_val, natCast_zmod_val, sub_eq_zero] at hmod_M
  exact hmod_M

/-- A subset $H \subseteq \mathbb{Z}/M\mathbb{Z}$ is step-closed if membership in $H$ depends
only on $\gcd(\mathrm{val}(x), M)$. -/
def IsStepClosed (M : ℕ) (H : Set (ZMod M)) : Prop :=
  ∀ ⦃x y : ZMod M⦄, Nat.gcd x.val M = Nat.gcd y.val M → x ∈ H → y ∈ H

/-- Definitional unfolding of `ZMod.IsStepClosed`. -/
theorem isStepClosed_def (M : ℕ) (H : Set (ZMod M)) :
    IsStepClosed M H =
      (∀ ⦃x y : ZMod M⦄, Nat.gcd x.val M = Nat.gcd y.val M → x ∈ H → y ∈ H) := by rfl

/-- Logical equivalence unfolding `ZMod.IsStepClosed`. -/
@[simp, grind =]
theorem isStepClosed_iff {M : ℕ} {H : Set (ZMod M)} :
    IsStepClosed M H ↔
      ∀ ⦃x y : ZMod M⦄, Nat.gcd x.val M = Nat.gcd y.val M → x ∈ H → y ∈ H := by rfl

/-- A subset $H \subseteq \mathbb{Z}/M\mathbb{Z}$ is step-closed if and only if it is invariant
under multiplication by units in $(\mathbb{Z}/M\mathbb{Z})^\times$. -/
theorem isStepClosed_iff_forall_unitMul (M : ℕ) [NeZero M] (H : Set (ZMod M)) :
    IsStepClosed M H ↔ ∀ (u : (ZMod M)ˣ) (x : ZMod M), x ∈ H → (u : ZMod M) * x ∈ H := by
  refine ⟨fun h u x hx ↦ h (gcd_unit_mul_val u x).symm hx, fun h x y hgcd hx ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_unit_mul_eq_of_gcd_val_eq hgcd
  exact h u x hx

/-- Every exact-$\gcd$ stratum $H_m = \{x \in \mathbb{Z}/M\mathbb{Z} : \gcd(\mathrm{val}(x), M) =
m\}$ is step-closed. -/
theorem isStepClosed_gcdStratum (M m : ℕ) [NeZero M] :
    IsStepClosed M (gcdStratum M m : Set (ZMod M)) := by
  intro x y hgcd hx
  simp only [Finset.mem_coe, mem_gcdStratum_iff] at hx ⊢
  exact hgcd.symm.trans hx

/-- The zero locus of the discrete Fourier transform of `setRealWeight A` is step-closed. -/
theorem isStepClosed_zeroSet_dft_setRealWeight {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    IsStepClosed M {ξ : ZMod M | 𝓕 (Complex.ofReal ∘ setRealWeight A) ξ = 0} := by
  intro ξ₁ ξ₂ hgcd hξ₁
  simp only [Set.mem_ofPred_eq] at hξ₁ ⊢
  set g := Nat.gcd ξ₁.val M
  have hg_dvd : g ∣ M := Nat.gcd_dvd_right ξ₁.val M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right ξ₁.val (NeZero.pos M)
  set m := M / g
  have hm_dvd : m ∣ M := Nat.div_dvd_of_dvd hg_dvd
  have hm_ne : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hg_dvd) hg_pos).ne'
  have hMm : M / m = g := Nat.div_div_self hg_dvd (NeZero.ne M)
  have hmem₁ : ξ₁ ∈ gcdStratum M (M / m) := by rw [mem_gcdStratum_iff, hMm]
  have hmem₂ : ξ₂ ∈ gcdStratum M (M / m) := by rw [mem_gcdStratum_iff, hMm, ← hgcd]
  rw [dft_setRealWeight_eq_zero_iff_cyclotomic_dvd hm_dvd hm_ne A hmem₂,
    ← dft_setRealWeight_eq_zero_iff_cyclotomic_dvd hm_dvd hm_ne A hmem₁]
  exact hξ₁

/-- The support of the discrete Fourier transform of `setRealWeight A` is step-closed. -/
theorem isStepClosed_support_dft_setRealWeight {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    IsStepClosed M (Function.support (𝓕 (Complex.ofReal ∘ setRealWeight A))) := by
  intro ξ₁ ξ₂ hgcd hξ₁ hξ₂
  exact hξ₁ (isStepClosed_zeroSet_dft_setRealWeight A hgcd.symm hξ₂)

/-- A function $f : \mathbb{Z}/M\mathbb{Z} \to \alpha$ is an exact-$\gcd$ step function if
$f(x) = f(y)$ whenever $\gcd(\mathrm{val}(x), M) = \gcd(\mathrm{val}(y), M)$. -/
def IsStepFun (M : ℕ) {α : Type*} (f : ZMod M → α) : Prop :=
  ∀ ⦃x y : ZMod M⦄, Nat.gcd x.val M = Nat.gcd y.val M → f x = f y

/-- Definitional unfolding of `ZMod.IsStepFun`. -/
theorem isStepFun_def (M : ℕ) {α : Type*} (f : ZMod M → α) :
    IsStepFun M f = (∀ ⦃x y : ZMod M⦄, Nat.gcd x.val M = Nat.gcd y.val M → f x = f y) := by rfl

/-- Logical equivalence unfolding `ZMod.IsStepFun`. -/
@[simp, grind =]
theorem isStepFun_iff {M : ℕ} {α : Type*} {f : ZMod M → α} :
    IsStepFun M f ↔ ∀ ⦃x y : ZMod M⦄, Nat.gcd x.val M = Nat.gcd y.val M → f x = f y := by rfl

/-- A function $f : \mathbb{Z}/M\mathbb{Z} \to \alpha$ is a step function if and only if it is
invariant under multiplication by units in $(\mathbb{Z}/M\mathbb{Z})^\times$. -/
theorem isStepFun_iff_forall_unitMul (M : ℕ) [NeZero M] {α : Type*} (f : ZMod M → α) :
    IsStepFun M f ↔ ∀ (u : (ZMod M)ˣ) (x : ZMod M), f ((u : ZMod M) * x) = f x := by
  refine ⟨fun h u x ↦ h (gcd_unit_mul_val u x), fun h x y hgcd ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_unit_mul_eq_of_gcd_val_eq hgcd
  exact (h u x).symm

/-- Every step function on $\mathbb{Z}/M\mathbb{Z}$ is even ($f(-x) = f(x)$). -/
theorem isStepFun_even {M : ℕ} [NeZero M] {α : Type*} {f : ZMod M → α} (hf : IsStepFun M f) :
    Function.Even f := by
  intro x
  have h := (isStepFun_iff_forall_unitMul M f).mp hf (-1 : (ZMod M)ˣ) x
  simpa using h

/-- Post-composition preserves `ZMod.IsStepFun`. -/
theorem IsStepFun.comp {M : ℕ} {α β : Type*} {f : ZMod M → α}
    (hf : IsStepFun M f) (g : α → β) :
    IsStepFun M (g ∘ f) :=
  fun _ _ hgcd ↦ congrArg g (hf hgcd)

/-- The indicator function `setRealWeight (gcdStratum M m)` of an exact-$\gcd$ stratum is a step
function. -/
theorem isStepFun_setRealWeight_gcdStratum (M m : ℕ) [NeZero M] :
    IsStepFun M (setRealWeight (gcdStratum M m)) := by
  intro x y hgcd
  simp only [setRealWeight_apply, mem_gcdStratum_iff, hgcd]

/-- The $\mathbb{R}$-linear submodule of real-valued exact-$\gcd$ step functions on
$\mathbb{Z}/M\mathbb{Z}$. -/
def stepSubmodule (M : ℕ) : Submodule ℝ (ZMod M → ℝ) where
  carrier := {f : ZMod M → ℝ | IsStepFun M f}
  zero_mem' _ _ _ := rfl
  add_mem' {f g} hf hg _ _ hgcd := by
    simp only [Pi.add_apply, hf hgcd, hg hgcd]
  smul_mem' c {f} hf _ _ hgcd := by
    simp only [Pi.smul_apply, smul_eq_mul, hf hgcd]

/-- Definitional unfolding of `ZMod.stepSubmodule`. -/
theorem stepSubmodule_def (M : ℕ) :
    (stepSubmodule M : Set (ZMod M → ℝ)) = {f : ZMod M → ℝ | IsStepFun M f} := by rfl

/-- Carrier membership characterization for `ZMod.stepSubmodule`. -/
@[simp, grind =]
theorem mem_stepSubmodule_iff {M : ℕ} {f : ZMod M → ℝ} :
    f ∈ stepSubmodule M ↔ IsStepFun M f := by rfl

/-- Discrete Fourier transform of the indicator of the exact-$\gcd$ stratum $H_m$: for $m \mid M$
and $\xi \in \mathbb{Z}/M\mathbb{Z}$,
`𝓕 (Complex.ofReal ∘ setRealWeight (gcdStratum M m)) ξ` equals
`(PaperLib.Nat.ramanujanSum (M / m) ξ.val : ℂ)`. -/
theorem dft_gcdStratum_eq_ramanujanSum {M m : ℕ} [NeZero M] (hm : m ∣ M) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ setRealWeight (gcdStratum M m)) ξ =
      (PaperLib.Nat.ramanujanSum (M / m) ξ.val : ℂ) := by
  rw [dft_apply, ← sum_gcdStratum_stdAddChar hm ξ]
  have hsum :
      (∑ j : ZMod M, stdAddChar (-(j * ξ)) • (Complex.ofReal ∘ setRealWeight (gcdStratum M m)) j) =
        ∑ j ∈ gcdStratum M m, stdAddChar ((-j) * ξ) := by
    simp_rw [Function.comp_apply, setRealWeight_apply, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_boole, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, neg_mul]
  rw [hsum]
  refine Finset.sum_equiv (Equiv.neg (ZMod M)) (fun j ↦ ?_) (fun j _ ↦ by simp)
  simp only [Equiv.neg_apply, mem_gcdStratum_iff]
  have hneg_gcd := gcd_unit_mul_val (-1 : (ZMod M)ˣ) j
  simp only [Units.val_neg, Units.val_one, neg_one_mul] at hneg_gcd
  rw [hneg_gcd]

/-- Möbius divisor-sum expansion of the discrete Fourier transform of
`setRealWeight (gcdStratum M m)`: for $m \mid M$ and $\xi \in \mathbb{Z}/M\mathbb{Z}$,
`𝓕 (Complex.ofReal ∘ setRealWeight (gcdStratum M m)) ξ` equals
`∑ d ∈ (Nat.gcd (M / m) ξ.val).divisors, (d : ℂ) * (μ ((M / m) / d) : ℂ)`. -/
theorem dft_gcdStratum_eq_sum_moebius {M m : ℕ} [NeZero M] (hm : m ∣ M) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ setRealWeight (gcdStratum M m)) ξ =
      ∑ d ∈ (Nat.gcd (M / m) ξ.val).divisors, (d : ℂ) * (μ ((M / m) / d) : ℂ) := by
  rw [dft_gcdStratum_eq_ramanujanSum hm ξ, PaperLib.Nat.ramanujanSum_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast]

/-- The discrete Fourier transform of any real step function on $\mathbb{Z}/M\mathbb{Z}$ is again
a step function on $\mathbb{Z}/M\mathbb{Z}$. -/
theorem isStepFun_dft {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : IsStepFun M f) :
    IsStepFun M (𝓕 (Complex.ofReal ∘ f)) := by
  rw [isStepFun_iff_forall_unitMul]
  intro u ξ
  have hcomp :
      (fun j : ZMod M ↦ (Complex.ofReal ∘ f) ((u⁻¹).val * j)) = Complex.ofReal ∘ f := by
    ext j
    exact congrArg Complex.ofReal ((isStepFun_iff_forall_unitMul M f).mp hf u⁻¹ j)
  have hdft := dft_comp_unitMul (Complex.ofReal ∘ f) u⁻¹ ξ
  rw [inv_inv, hcomp] at hdft
  exact hdft.symm

/-- For every real step function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$, its discrete Fourier
transform has vanishing imaginary part at every frequency $\xi \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem im_dft_eq_zero_of_isStepFun {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : IsStepFun M f)
    (ξ : ZMod M) :
    (𝓕 (Complex.ofReal ∘ f) ξ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [dft_apply, map_sum]
  have hsum :
      (∑ j : ZMod M, starRingEnd ℂ (stdAddChar (-(j * ξ)) • (Complex.ofReal ∘ f) j)) =
        ∑ j : ZMod M, stdAddChar (-((-j) * ξ)) • (Complex.ofReal ∘ f) (-j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      isStepFun_even hf j, neg_mul]
    congr 1
    rw [stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv, ← stdAddChar_apply,
      ← AddChar.map_neg_eq_inv, neg_neg]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun _ ↦ rfl

/-- The real-valued discrete Fourier transform of $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$,
defined as the real part of `𝓕 (Complex.ofReal ∘ f)`. -/
noncomputable def dftReal (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) : ℝ :=
  (𝓕 (Complex.ofReal ∘ f) ξ).re

/-- Function-level definitional formula for `ZMod.dftReal`. -/
theorem dftReal_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    dftReal M f = fun ξ ↦ (𝓕 (Complex.ofReal ∘ f) ξ).re := by rfl

/-- Pointwise evaluation formula for `ZMod.dftReal`. -/
@[simp, grind =]
theorem dftReal_apply (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) :
    dftReal M f ξ = (𝓕 (Complex.ofReal ∘ f) ξ).re := by rfl

/-- For any real step function $f$, its complex DFT equals the complex coercion of `dftReal M f`. -/
theorem dft_of_isStepFun_eq_ofReal_dftReal {M : ℕ} [NeZero M] (f : ZMod M → ℝ)
    (hf : IsStepFun M f) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ f) ξ = (dftReal M f ξ : ℂ) := by
  apply Complex.ext
  · simp [dftReal_apply]
  · simp [im_dft_eq_zero_of_isStepFun f hf ξ]

/-- `dftReal M` preserves step functions. -/
theorem isStepFun_dftReal {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : IsStepFun M f) :
    IsStepFun M (dftReal M f) :=
  (isStepFun_dft f hf).comp Complex.re

/-- Ramanujan-sum expansion of `dftReal M f` for a step function $f$:
$\mathrm{dftReal}_M(f)(\xi) =
\sum_{d \mid M} f(d \bmod M)\,c_{M/d}^{\mathrm{div}}(\mathrm{val}(\xi))$. -/
theorem dftReal_eq_sum_divisors_ramanujanSum {M : ℕ} [NeZero M] (f : ZMod M → ℝ)
    (hf : IsStepFun M f) (ξ : ZMod M) :
    dftReal M f ξ =
      ∑ d ∈ M.divisors, f (d : ZMod M) * (PaperLib.Nat.ramanujanSum (M / d) ξ.val : ℝ) := by
  have hd_gcd : ∀ d ∈ M.divisors, Nat.gcd (d : ZMod M).val M = d := fun d hd ↦ by
    have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
    rcases eq_or_lt_of_le (Nat.le_of_dvd (NeZero.pos M) hd_dvd) with rfl | hd_lt
    · simp
    · rw [val_natCast_of_lt hd_lt, Nat.gcd_eq_left hd_dvd]
  have hdft_eq : 𝓕 (Complex.ofReal ∘ f) ξ =
      ∑ d ∈ M.divisors, (f (d : ZMod M) : ℂ) * (PaperLib.Nat.ramanujanSum (M / d) ξ.val : ℂ) := by
    rw [dft_apply,
      ← Finset.sum_fiberwise_of_maps_to (g := fun j : ZMod M ↦ Nat.gcd j.val M)
        (fun j _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right j.val M, NeZero.ne M⟩)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcongr :
        (∑ j : ZMod M with Nat.gcd j.val M = d,
            stdAddChar (-(j * ξ)) • (Complex.ofReal ∘ f) j) =
          (f (d : ZMod M) : ℂ) * ∑ j ∈ gcdStratum M d, stdAddChar (-(j * ξ)) := by
      rw [gcdStratum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_gcd : Nat.gcd j.val M = d := (Finset.mem_filter.mp hj).2
      have hfj : f j = f (d : ZMod M) := hf (hj_gcd.trans (hd_gcd d hd).symm)
      simp [Function.comp_apply, hfj, mul_comm]
    have hstratum :
        (∑ j ∈ gcdStratum M d, stdAddChar (-(j * ξ))) =
          𝓕 (Complex.ofReal ∘ setRealWeight (gcdStratum M d)) ξ := by
      rw [dft_apply]
      simp_rw [Function.comp_apply, setRealWeight_apply, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_boole, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcongr, hstratum, dft_gcdStratum_eq_ramanujanSum (Nat.dvd_of_mem_divisors hd) ξ]
  rw [dftReal_apply, hdft_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real Fourier inversion on step functions: applying `dftReal M` twice scales $f$ by $M$. -/
theorem dftReal_dftReal_of_isStepFun {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : IsStepFun M f) :
    dftReal M (dftReal M f) = (M : ℝ) • f := by
  ext z
  have hcomp : Complex.ofReal ∘ dftReal M f = 𝓕 (Complex.ofReal ∘ f) :=
    funext fun ξ ↦ (dft_of_isStepFun_eq_ofReal_dftReal f hf ξ).symm
  rw [dftReal_apply, hcomp, dft_dft]
  dsimp only
  rw [Function.comp_apply, isStepFun_even hf z, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re, Pi.smul_apply, smul_eq_mul]

/-- The unit-group average of $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$, defined by
`unitAverage M f z = (M.totient : ℝ)⁻¹ * ∑ u : (ZMod M)ˣ, f ((u : ZMod M) * z)`. -/
noncomputable def unitAverage (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (z : ZMod M) : ℝ :=
  (M.totient : ℝ)⁻¹ * ∑ u : (ZMod M)ˣ, f ((u : ZMod M) * z)

/-- Function-level definitional formula for `ZMod.unitAverage`. -/
theorem unitAverage_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    unitAverage M f = fun z ↦ (M.totient : ℝ)⁻¹ * ∑ u : (ZMod M)ˣ, f ((u : ZMod M) * z) := by rfl

/-- Pointwise evaluation formula for `ZMod.unitAverage`. -/
@[simp, grind =]
theorem unitAverage_apply (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (z : ZMod M) :
    unitAverage M f z = (M.totient : ℝ)⁻¹ * ∑ u : (ZMod M)ˣ, f ((u : ZMod M) * z) := by rfl

/-- `unitAverage M f z` equals the average of $f(r z)$ over $r \in H_1$ (`gcdStratum M 1`). -/
theorem unitAverage_eq_avg_gcdStratum_one (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (z : ZMod M) :
    unitAverage M f z =
      ((gcdStratum M 1).card : ℝ)⁻¹ * ∑ r ∈ gcdStratum M 1, f (r * z) := by
  have hmem_unit : ∀ u : (ZMod M)ˣ, (u : ZMod M) ∈ gcdStratum M 1 := fun u ↦ by
    rw [mem_gcdStratum_iff]
    have hcop : Nat.Coprime (u : ZMod M).val M := by
      rw [← ZMod.isUnit_iff_coprime, natCast_zmod_val]
      exact u.isUnit
    exact hcop.gcd_eq_one
  have hsurj : ∀ r ∈ gcdStratum M 1, ∃ u : (ZMod M)ˣ, (u : ZMod M) = r := fun r hr ↦ by
    rw [mem_gcdStratum_iff] at hr
    have hu : IsUnit r := by
      rw [← natCast_zmod_val r, ZMod.isUnit_iff_coprime]
      exact hr
    obtain ⟨u, rfl⟩ := hu
    exact ⟨u, rfl⟩
  have hbij :
      (∑ u : (ZMod M)ˣ, f ((u : ZMod M) * z)) = ∑ r ∈ gcdStratum M 1, f (r * z) :=
    Finset.sum_bij (fun (u : (ZMod M)ˣ) _ ↦ (u : ZMod M)) (fun u _ ↦ hmem_unit u)
      (fun _ _ _ _ h ↦ Units.ext h) (fun r hr ↦ by
        obtain ⟨u, rfl⟩ := hsurj r hr; exact ⟨u, Finset.mem_univ u, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcard : (gcdStratum M 1).card = M.totient := by
    rw [← ZMod.card_units_eq_totient]
    exact (Finset.card_bij (fun (u : (ZMod M)ˣ) _ ↦ (u : ZMod M)) (fun u _ ↦ hmem_unit u)
      (fun _ _ _ _ h ↦ Units.ext h) (fun r hr ↦ by
        obtain ⟨u, rfl⟩ := hsurj r hr; exact ⟨u, Finset.mem_univ u, rfl⟩)).symm
  rw [unitAverage_apply, hbij, hcard]

/-- `unitAverage M f` is an exact-$\gcd$ step function for every $f : \mathbb{Z}/M\mathbb{Z} \to
\mathbb{R}$. -/
theorem isStepFun_unitAverage (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    IsStepFun M (unitAverage M f) := by
  rw [isStepFun_iff_forall_unitMul]
  intro v z
  simp only [unitAverage_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u ↦ ?_
  simp [mul_assoc]

/-- `unitAverage M` fixes every step function on $\mathbb{Z}/M\mathbb{Z}$. -/
theorem unitAverage_of_isStepFun {M : ℕ} [NeZero M] {f : ZMod M → ℝ} (hf : IsStepFun M f) :
    unitAverage M f = f := by
  have htot : (M.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  ext z
  rw [unitAverage_apply]
  have hsum : (∑ u : (ZMod M)ˣ, f ((u : ZMod M) * z)) = ∑ _u : (ZMod M)ˣ, f z :=
    Finset.sum_congr rfl fun u _ ↦ (isStepFun_iff_forall_unitMul M f).mp hf u z
  rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    inv_mul_cancel_left₀ htot]

/-- `unitAverage M` applied to `0` is `0`. -/
@[simp]
theorem unitAverage_zero (M : ℕ) [NeZero M] : unitAverage M 0 = 0 := by
  ext z
  simp

/-- `unitAverage M` preserves the total sum over $\mathbb{Z}/M\mathbb{Z}$. -/
theorem sum_unitAverage (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    ∑ z : ZMod M, unitAverage M f z = ∑ z : ZMod M, f z := by
  have htot : (M.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  simp_rw [unitAverage_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ u : (ZMod M)ˣ,
      (∑ z : ZMod M, f ((u : ZMod M) * z)) = ∑ z : ZMod M, f z := fun u ↦
    Fintype.sum_equiv u.mulLeft _ _ fun _ ↦ rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    inv_mul_cancel_left₀ htot]

/-- Discrete Fourier transform of `unitAverage M f`:
`𝓕 (Complex.ofReal ∘ unitAverage M f) ξ` equals
`(M.totient : ℂ)⁻¹ * ∑ u : (ZMod M)ˣ, 𝓕 (Complex.ofReal ∘ f) ((u : ZMod M) * ξ)`. -/
theorem dft_unitAverage (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ unitAverage M f) ξ =
      (M.totient : ℂ)⁻¹ * ∑ u : (ZMod M)ˣ, 𝓕 (Complex.ofReal ∘ f) ((u : ZMod M) * ξ) := by
  rw [dft_apply]
  have hexpand :
      (∑ z : ZMod M, stdAddChar (-(z * ξ)) • (Complex.ofReal ∘ unitAverage M f) z) =
        (M.totient : ℂ)⁻¹ *
          ∑ u : (ZMod M)ˣ, 𝓕 (fun z : ZMod M ↦ (Complex.ofReal ∘ f) ((u : ZMod M) * z)) ξ := by
    simp_rw [Function.comp_apply, unitAverage_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [dft_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hexpand]
  congr 1
  simp_rw [dft_comp_unitMul (Complex.ofReal ∘ f) _ ξ]
  exact Fintype.sum_equiv (Equiv.inv (ZMod M)ˣ) _ _ fun _ ↦ rfl

end StepFunctionsAndRamanujanDFT

/-! ### Classic Cuboids and Real Cyclotomic Cuboid Test -/

section ClassicCuboids

/-- A classic $M$-cuboid $\Delta$ on $\mathbb{Z}/M\mathbb{Z}$, specified by a base vertex
$c \in \mathbb{Z}/M\mathbb{Z}$ and step multipliers $c_p \in \{1, \dots, p - 1\}$ for each
prime factor $p \mid M$. -/
@[ext]
structure ClassicCuboid (M : ℕ) where
  /-- Base vertex $c \in \mathbb{Z}/M\mathbb{Z}$. -/
  base : ZMod M
  /-- Step multipliers $c_p$ for prime factors $p \mid M$. -/
  coeff : ℕ → ℕ
  /-- Each active prime multiplier satisfies $1 \le c_p < p$. -/
  coeff_mem : ∀ p ∈ M.primeFactors, 1 ≤ coeff p ∧ coeff p < p

/-- The step family $d_p = c_p (M / p) \bmod M$ of a classic cuboid `Δ : ClassicCuboid M`. -/
def ClassicCuboid.steps {M : ℕ} (Δ : ClassicCuboid M) (p : ℕ) : ZMod M :=
  ((Δ.coeff p * (M / p) : ℕ) : ZMod M)

/-- Function-level definitional formula for `ZMod.ClassicCuboid.steps`. -/
theorem ClassicCuboid.steps_def {M : ℕ} (Δ : ClassicCuboid M) :
    Δ.steps = fun p ↦ ((Δ.coeff p * (M / p) : ℕ) : ZMod M) := by rfl

/-- Pointwise evaluation formula for `ZMod.ClassicCuboid.steps`. -/
@[simp, grind =]
theorem ClassicCuboid.steps_apply {M : ℕ} (Δ : ClassicCuboid M) (p : ℕ) :
    Δ.steps p = ((Δ.coeff p * (M / p) : ℕ) : ZMod M) := by rfl

/-- The $S$-indexed vertex $c + \sum_{p \in S} c_p (M / p) \in \mathbb{Z}/M\mathbb{Z}$ of a
classic cuboid `Δ : ClassicCuboid M` for $S \subseteq \mathcal{P}_M$. -/
def ClassicCuboid.vertex {M : ℕ} (Δ : ClassicCuboid M) (S : Finset ℕ) : ZMod M :=
  Δ.base + ∑ p ∈ S, Δ.steps p

/-- Function-level definitional formula for `ZMod.ClassicCuboid.vertex`. -/
theorem ClassicCuboid.vertex_def {M : ℕ} (Δ : ClassicCuboid M) :
    Δ.vertex = fun S ↦ Δ.base + ∑ p ∈ S, Δ.steps p := by rfl

/-- Pointwise evaluation formula for `ZMod.ClassicCuboid.vertex`. -/
@[simp, grind =]
theorem ClassicCuboid.vertex_apply {M : ℕ} (Δ : ClassicCuboid M) (S : Finset ℕ) :
    Δ.vertex S = Δ.base + ∑ p ∈ S, Δ.steps p := by rfl

/-- The finite set of vertices $\{c + \sum_{p \in S} c_p (M / p) : S \subseteq \mathcal{P}_M\}$
of a classic cuboid `Δ : ClassicCuboid M`. -/
def ClassicCuboid.vertices {M : ℕ} (Δ : ClassicCuboid M) : Finset (ZMod M) :=
  M.primeFactors.powerset.image Δ.vertex

/-- Definitional formula for `ZMod.ClassicCuboid.vertices`. -/
theorem ClassicCuboid.vertices_def {M : ℕ} (Δ : ClassicCuboid M) :
    Δ.vertices = M.primeFactors.powerset.image Δ.vertex := by rfl

/-- Membership characterization for `ZMod.ClassicCuboid.vertices`. -/
@[simp, grind =]
theorem ClassicCuboid.mem_vertices_iff {M : ℕ} (Δ : ClassicCuboid M) (z : ZMod M) :
    z ∈ Δ.vertices ↔ ∃ S ⊆ M.primeFactors, Δ.vertex S = z := by
  simp [ClassicCuboid.vertices_def]

/-- The alternating vertex weight `cuboidWeight M.primeFactors Δ.base Δ.steps` of any
`Δ : ClassicCuboid M` satisfies `ZMod.IsClassicCuboid`. -/
theorem ClassicCuboid.isClassicCuboid_cuboidWeight {M : ℕ} (Δ : ClassicCuboid M) :
    IsClassicCuboid (cuboidWeight M.primeFactors Δ.base Δ.steps) := by
  rw [isClassicCuboid_iff, isCuboidOfType_iff, activePrimes_classicCuboidExponents]
  refine ⟨Δ.base, Δ.steps, fun p hp ↦ ?_, rfl⟩
  simp only [classicCuboidExponents_apply, hp, ↓reduceIte, pow_one, ClassicCuboid.steps_apply]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨hc1, hcp⟩ := Δ.coeff_mem p hp
  have hcop : Nat.Coprime (Δ.coeff p) p :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1 hcp)).symm
  rw [ZMod.val_natCast, ← Nat.gcd_rec M (Δ.coeff p * (M / p)), Nat.gcd_comm]
  conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hp_dvd]
  rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

/-- Alternating vertex evaluation of $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$ on a classic
$M$-cuboid $\Delta$:
$\mathrm{eval}_M(f, \Delta) =
\sum_{S \subseteq \mathcal{P}_M} (-1)^{|S|} f(c + \sum_{p \in S} c_p (M / p))$. -/
def realCuboidEval (M : ℕ) (f : ZMod M → ℝ) (Δ : ClassicCuboid M) : ℝ :=
  ∑ S ∈ M.primeFactors.powerset,
    (-1 : ℝ) ^ S.card * f (Δ.base + ∑ p ∈ S, ((Δ.coeff p * (M / p) : ℕ) : ZMod M))

/-- Function-level definitional formula for `ZMod.realCuboidEval`. -/
theorem realCuboidEval_def (M : ℕ) (f : ZMod M → ℝ) :
    realCuboidEval M f = fun Δ ↦
      ∑ S ∈ M.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * f (Δ.base + ∑ p ∈ S, ((Δ.coeff p * (M / p) : ℕ) : ZMod M)) := by rfl

/-- Pointwise evaluation formula for `ZMod.realCuboidEval`. -/
@[simp, grind =]
theorem realCuboidEval_apply (M : ℕ) (f : ZMod M → ℝ) (Δ : ClassicCuboid M) :
    realCuboidEval M f Δ =
      ∑ S ∈ M.primeFactors.powerset,
        (-1 : ℝ) ^ S.card * f (Δ.base + ∑ p ∈ S, ((Δ.coeff p * (M / p) : ℕ) : ZMod M)) := by rfl

/-- `realCuboidEval M f Δ` agrees with pairing `f` against `cuboidWeight` on
$\mathbb{Z}/M\mathbb{Z}$. -/
theorem realCuboidEval_eq_sum_cuboidWeight {M : ℕ} [NeZero M] (f : ZMod M → ℝ)
    (Δ : ClassicCuboid M) :
    realCuboidEval M f Δ =
      ∑ z : ZMod M, (cuboidWeight M.primeFactors Δ.base Δ.steps z : ℝ) * f z := by
  rw [realCuboidEval_apply]
  simp_rw [cuboidWeight_apply, ClassicCuboid.steps_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm :
      (∑ z : ZMod M,
          ((if Δ.base + ∑ p ∈ S, ((Δ.coeff p * (M / p) : ℕ) : ZMod M) = z then
            (-1 : ℤ) ^ S.card else 0 : ℤ) : ℝ) * f z) =
        (-1 : ℝ) ^ S.card * f (Δ.base + ∑ p ∈ S, ((Δ.coeff p * (M / p) : ℕ) : ZMod M)) := by
    rw [Finset.sum_eq_single (Δ.base + ∑ p ∈ S, ((Δ.coeff p * (M / p) : ℕ) : ZMod M))]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Int.cast_pow, Int.cast_neg,
        Int.cast_one, mul_comm]
    · intro z _ hz
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hz), Int.cast_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hterm.symm

private noncomputable def cuboidKernel (M : ℕ) (c : ℕ → ℕ) (y : ZMod M) : ℝ :=
  ∑ S ∈ M.primeFactors.powerset,
    if (- ∑ p ∈ S, ((c p * (M / p) : ℕ) : ZMod M)) = y then (-1 : ℝ) ^ S.card else 0

private lemma realConv_cuboidKernel_eq_realCuboidEval {M : ℕ} [NeZero M] (f : ZMod M → ℝ)
    (c : ℕ → ℕ) (hc : ∀ p ∈ M.primeFactors, 1 ≤ c p ∧ c p < p) (b : ZMod M) :
    realConv f (cuboidKernel M c) b = realCuboidEval M f ⟨b, c, hc⟩ := by
  rw [realConv_apply, realCuboidEval_apply]
  simp_rw [cuboidKernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let s : ZMod M := ∑ p ∈ S, ((c p * (M / p) : ℕ) : ZMod M)
  have hsingle :
      (∑ y : ZMod M, f y * if -s = b - y then (-1 : ℝ) ^ S.card else 0) =
        (-1 : ℝ) ^ S.card * f (b + s) := by
    rw [Finset.sum_eq_single (b + s)]
    · have heq : -s = b - (b + s) := by ring
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_comm]
    · intro y _ hy
      have hne : ¬ (-s = b - y) := fun h ↦ hy (by
        calc y = b - (b - y) := (sub_sub_cancel b y).symm
          _ = b - (-s) := by rw [h]
          _ = b + s := sub_neg_eq_add b s)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hsingle

private lemma prod_one_sub_eq_sum_powerset {α : Type*} [CommRing α] (J : Finset ℕ) (g : ℕ → α) :
    (∏ p ∈ J, (1 - g p)) = ∑ S ∈ J.powerset, (-1 : α) ^ S.card * ∏ p ∈ S, g p := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert p J hp ih =>
    rw [Finset.prod_insert hp, ih, Finset.powerset_insert, Finset.sum_union]
    · have himg :
          (∑ S ∈ J.powerset.image (insert p), (-1 : α) ^ S.card * ∏ q ∈ S, g q) =
            - g p * ∑ S ∈ J.powerset, (-1 : α) ^ S.card * ∏ q ∈ S, g q := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hpS : p ∉ S := fun h ↦ hp (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hpS, Finset.prod_insert hpS, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hp₁ : p ∉ S₁ := fun h ↦ hp (Finset.mem_powerset.mp hS₁ h)
          have hp₂ : p ∉ S₂ := fun h ↦ hp (Finset.mem_powerset.mp hS₂ h)
          simpa [Finset.erase_insert hp₁, Finset.erase_insert hp₂] using congrArg (·.erase p) heq
      rw [himg]
      ring
    · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact hp (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self p T))

private lemma stdAddChar_sum {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (g : ι → ZMod M) :
    stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, stdAddChar (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma dft_cuboidKernel_eq_prod {M : ℕ} [NeZero M] (c : ℕ → ℕ) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ cuboidKernel M c) ξ =
      ∏ p ∈ M.primeFactors, (1 - stdAddChar (((c p * (M / p) : ℕ) : ZMod M) * ξ)) := by
  rw [dft_apply, prod_one_sub_eq_sum_powerset]
  simp_rw [Function.comp_apply, cuboidKernel, Complex.ofReal_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let s : ZMod M := ∑ p ∈ S, ((c p * (M / p) : ℕ) : ZMod M)
  have hsingle :
      (∑ y : ZMod M, stdAddChar (-(y * ξ)) *
          ((if -s = y then (-1 : ℝ) ^ S.card else 0 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ S.card * stdAddChar (s * ξ) := by
    rw [Finset.sum_eq_single (-s)]
    · simp [mul_comm]
    · intro y _ hy
      simp [hy.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsingle]
  congr 1
  dsimp [s]
  rw [Finset.sum_mul, stdAddChar_sum]

private lemma dft_cuboidKernel_ne_zero_iff_mem_gcdStratum_one {M : ℕ} [NeZero M] {c : ℕ → ℕ}
    (hc : ∀ p ∈ M.primeFactors, 1 ≤ c p ∧ c p < p) (ξ : ZMod M) :
    𝓕 (Complex.ofReal ∘ cuboidKernel M c) ξ ≠ 0 ↔ ξ ∈ gcdStratum M 1 := by
  rw [dft_cuboidKernel_eq_prod, Finset.prod_ne_zero_iff, mem_gcdStratum_iff]
  have hfactor : ∀ p ∈ M.primeFactors,
      (1 - stdAddChar (((c p * (M / p) : ℕ) : ZMod M) * ξ) ≠ 0) ↔ ¬ (p ∣ ξ.val) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨hc1, hcp⟩ := hc p hp
    have hcop : Nat.Coprime p (c p) :=
      hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1 hcp)
    have hq_pos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hp_dvd) hp_prime.pos
    have hcast : ((c p * (M / p) : ℕ) : ZMod M) * ξ = ((c p * (M / p) * ξ.val : ℕ) : ZMod M) := by
      conv_lhs => rw [← natCast_zmod_val ξ]
      rw [← Nat.cast_mul]
    rw [ne_eq, sub_eq_zero, eq_comm, ← (stdAddChar (N := M)).map_zero_eq_one,
      injective_stdAddChar.eq_iff, hcast, ZMod.natCast_eq_zero_iff]
    have hdvd_iff : M ∣ c p * (M / p) * ξ.val ↔ p ∣ ξ.val := by
      conv_lhs =>
        arg 1
        rw [← Nat.mul_div_cancel' hp_dvd]
      rw [show c p * (M / p) * ξ.val = (c p * ξ.val) * (M / p) by ring,
        mul_dvd_mul_iff_right hq_pos.ne']
      exact hcop.dvd_mul_left
    exact not_congr hdvd_iff
  refine ⟨fun hall ↦ ?_, fun hgcd p hp ↦ ?_⟩
  · by_contra hne1
    have hgcd_ne0 : Nat.gcd ξ.val M ≠ 0 := Nat.gcd_ne_zero_right (NeZero.ne M)
    obtain ⟨p, hp_prime, hp_dvd_g⟩ := Nat.exists_prime_and_dvd hne1
    have hp_mem : p ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_g.trans (Nat.gcd_dvd_right ξ.val M), NeZero.ne M⟩
    exact ((hfactor p hp_mem).mp (hall p hp_mem)) (hp_dvd_g.trans (Nat.gcd_dvd_left ξ.val M))
  · rw [hfactor p hp]
    intro hp_ξ
    have hp_dvd_g : p ∣ Nat.gcd ξ.val M :=
      Nat.dvd_gcd hp_ξ (Nat.dvd_of_mem_primeFactors hp)
    rw [hgcd] at hp_dvd_g
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hp_dvd_g

private lemma cyclotomic_real_dvd_realMaskPoly_iff_forall_translate {M : ℕ} [NeZero M]
    (f : ZMod M → ℝ) (c : ℕ → ℕ) (hc : ∀ p ∈ M.primeFactors, 1 ≤ c p ∧ c p < p) :
    Polynomial.cyclotomic M ℝ ∣ realMaskPoly M f ↔
      ∀ b : ZMod M, realCuboidEval M f ⟨b, c, hc⟩ = 0 := by
  have hconv :
      (∀ b : ZMod M, realCuboidEval M f ⟨b, c, hc⟩ = 0) ↔
        realConv f (cuboidKernel M c) = 0 := by
    simp_rw [← realConv_cuboidKernel_eq_realCuboidEval f c hc]
    exact ⟨fun h ↦ funext h, fun h b ↦ congrFun h b⟩
  have hdft_zero :
      realConv f (cuboidKernel M c) = 0 ↔
        ∀ ξ : ZMod M, 𝓕 (Complex.ofReal ∘ f) ξ * 𝓕 (Complex.ofReal ∘ cuboidKernel M c) ξ = 0 := by
    have hofReal :
        realConv f (cuboidKernel M c) = 0 ↔
          Complex.ofReal ∘ realConv f (cuboidKernel M c) = 0 := by
      refine ⟨fun h ↦ by rw [h]; rfl,
        fun h ↦ funext fun z ↦ Complex.ofReal_injective (congrFun h z)⟩
    rw [hofReal, ← dft.map_eq_zero_iff, funext_iff]
    simp_rw [dft_realConv_apply, Pi.zero_apply]
  rw [hconv, hdft_zero, cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero dvd_rfl (NeZero.ne M) f,
    Nat.div_self (NeZero.pos M)]
  refine ⟨fun hall ξ ↦ ?_, fun hall ξ hξ ↦ ?_⟩
  · by_cases hξ : ξ ∈ gcdStratum M 1
    · rw [hall ξ hξ, zero_mul]
    · have hk0 : 𝓕 (Complex.ofReal ∘ cuboidKernel M c) ξ = 0 := by
        by_contra hkne
        exact hξ ((dft_cuboidKernel_ne_zero_iff_mem_gcdStratum_one hc ξ).mp hkne)
      rw [hk0, mul_zero]
  · have hkne : 𝓕 (Complex.ofReal ∘ cuboidKernel M c) ξ ≠ 0 :=
      (dft_cuboidKernel_ne_zero_iff_mem_gcdStratum_one hc ξ).mpr hξ
    exact (mul_eq_zero.mp (hall ξ)).resolve_right hkne

/-- **Real Cyclotomic Cuboid Test**: for $M \ne 0$ and $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$,
$\Phi_M(X)$ divides `realMaskPoly M f` in $\mathbb{R}[X]$ if and only if `realCuboidEval M f Δ`
vanishes for every classic $M$-cuboid $\Delta$. -/
theorem cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    Polynomial.cyclotomic M ℝ ∣ realMaskPoly M f ↔
      ∀ Δ : ClassicCuboid M, realCuboidEval M f Δ = 0 := by
  have hc1 : ∀ p ∈ M.primeFactors, 1 ≤ (1 : ℕ) ∧ 1 < p :=
    fun _p hp ↦ ⟨le_rfl, (Nat.prime_of_mem_primeFactors hp).one_lt⟩
  exact ⟨fun hdvd Δ ↦
      (cyclotomic_real_dvd_realMaskPoly_iff_forall_translate f Δ.coeff Δ.coeff_mem).mp hdvd Δ.base,
    fun hall ↦
      (cyclotomic_real_dvd_realMaskPoly_iff_forall_translate f (fun _ ↦ 1) hc1).mpr
        fun b ↦ hall ⟨b, fun _ ↦ 1, hc1⟩⟩

/-- Canonical-step specialization of the real cuboid test:
$\Phi_M(X) \mid \mathrm{realMaskPoly}_M(f)$ if and only if `realCuboidEval M f` vanishes on all
translates of the unit-multiplier cuboid ($c_p = 1$). -/
theorem cyclotomic_real_dvd_realMaskPoly_iff_forall_canonicalCuboid {M : ℕ} [NeZero M]
    (f : ZMod M → ℝ) :
    Polynomial.cyclotomic M ℝ ∣ realMaskPoly M f ↔
      ∀ b : ZMod M,
        realCuboidEval M f
          ⟨b, fun _ ↦ 1, fun _p hp ↦ ⟨le_rfl, (Nat.prime_of_mem_primeFactors hp).one_lt⟩⟩ = 0 :=
  cyclotomic_real_dvd_realMaskPoly_iff_forall_translate f (fun _ ↦ 1)
    fun _p hp ↦ ⟨le_rfl, (Nat.prime_of_mem_primeFactors hp).one_lt⟩

end ClassicCuboids

/-! ### Concrete Nontrivial Witnesses on `ZMod 6` -/

section Witnesses

private lemma setMaskPoly_stdFiber_six_two :
    setMaskPoly (stdFiber (M := 6) 2) = 1 + X ^ 3 := by
  have hlt : ∀ k < 2, k * (6 / 2) < 6 := by decide
  rw [setMaskPoly_def, stdFiber_def, Finset.sum_image]
  · rw [Finset.sum_range_succ, Finset.sum_range_one,
      val_natCast_of_lt (hlt 0 (by decide)), val_natCast_of_lt (hlt 1 (by decide))]
    simp
  · intro k₁ hk₁ k₂ hk₂ heq
    have hval := congrArg ZMod.val heq
    rw [val_natCast_of_lt (hlt k₁ (Finset.mem_range.mp hk₁)),
      val_natCast_of_lt (hlt k₂ (Finset.mem_range.mp hk₂))] at hval
    omega

/-- Nontrivial positive witness on `ZMod 6`: the half-weighted $2$-fiber function
`f = (1 / 2 : ℝ) • setRealWeight (stdFiber (M := 6) 2)` is genuinely real-valued and nonzero,
its real mask polynomial is divisible by $\Phi_6(X)$, and its cuboid evaluation vanishes on every
`ClassicCuboid 6`. -/
theorem exists_realMaskPoly_cyclotomic_dvd_and_ne_zero_zmod_six :
    Nontrivial (ZMod 6) ∧
      ∃ f : ZMod 6 → ℝ, f ≠ 0 ∧
        Polynomial.cyclotomic 6 ℝ ∣ realMaskPoly 6 f ∧
        ∀ Δ : ClassicCuboid 6, realCuboidEval 6 f Δ = 0 := by
  have hdvdZ : Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly (stdFiber (M := 6) 2) := by
    rw [setMaskPoly_stdFiber_six_two, Polynomial.cyclotomic_six ℤ]
    exact ⟨X + 1, by ring⟩
  have hdvdR :
      Polynomial.cyclotomic 6 ℝ ∣
        realMaskPoly 6 ((1 / 2 : ℝ) • setRealWeight (stdFiber (M := 6) 2)) := by
    rw [realMaskPoly_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right ((cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff _).mpr hdvdZ) _
  refine ⟨ZMod.nontrivial_iff.mpr (by decide),
    (1 / 2 : ℝ) • setRealWeight (stdFiber (M := 6) 2), ?_, hdvdR, ?_⟩
  · intro h0
    have hmem : (0 : ZMod 6) ∈ stdFiber (M := 6) 2 :=
      mem_stdFiber_iff.mpr ⟨0, by decide, by simp⟩
    have hv := congrFun h0 0
    simp [setRealWeight_apply, hmem] at hv
  · exact (cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid _).mp hdvdR

/-- Nontrivial negative witness on `ZMod 6`: for the point indicator `setRealWeight {0}` and the
canonical cuboid `Δ` at base `0`, `realCuboidEval 6 (setRealWeight {0}) Δ = 1 ≠ 0`, and
$\Phi_6(X)$ does not divide `realMaskPoly 6 (setRealWeight {0})`. -/
theorem exists_realCuboidEval_ne_zero_and_not_cyclotomic_dvd_zmod_six :
    Nontrivial (ZMod 6) ∧
      ∃ (f : ZMod 6 → ℝ) (Δ : ClassicCuboid 6),
        realCuboidEval 6 f Δ ≠ 0 ∧ ¬ (Polynomial.cyclotomic 6 ℝ ∣ realMaskPoly 6 f) := by
  let Δ : ClassicCuboid 6 :=
    ⟨0, fun _ ↦ 1, fun _p hp ↦ ⟨le_rfl, (Nat.prime_of_mem_primeFactors hp).one_lt⟩⟩
  have heval : realCuboidEval 6 (setRealWeight ({0} : Finset (ZMod 6))) Δ = 1 := by
    have hpf : Nat.primeFactors 6 = {2, 3} := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, ?_⟩
      · have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
        rcases p with _ | _ | _ | _ | _ | _ | _ | p
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hp (by decide)
        · omega
      · rintro (rfl | rfl) <;> decide
    have hpow : ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} := by decide
    rw [realCuboidEval_apply, hpf, hpow,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, Finset.sum_empty, add_zero,
      Finset.card_singleton, pow_one, Finset.sum_singleton,
      Finset.card_pair (by decide : (2 : ℕ) ≠ 3),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      Δ, setRealWeight_apply, Finset.mem_singleton, zero_add, ite_true]
    have h2 : ((1 * (6 / 2) : ℕ) : ZMod 6) ≠ 0 := by decide
    have h3 : ((1 * (6 / 3) : ℕ) : ZMod 6) ≠ 0 := by decide
    have h23 : ((1 * (6 / 2) : ℕ) : ZMod 6) + ((1 * (6 / 3) : ℕ) : ZMod 6) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h23)]
    norm_num
  refine ⟨ZMod.nontrivial_iff.mpr (by decide), setRealWeight ({0} : Finset (ZMod 6)), Δ, ?_, ?_⟩
  · rw [heval]
    exact one_ne_zero
  · rw [cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid]
    intro hall
    exact one_ne_zero (heval.symm.trans (hall Δ))

/-- Nontrivial step-function witness on `ZMod 6`: `setRealWeight (gcdStratum 6 2)` is an
exact-$\gcd$ step function (with `dftReal 6` equal to `-1` at `1`), whereas
`setRealWeight ({1} : Finset (ZMod 6))` is not a step function. -/
theorem exists_isStepFun_and_not_isStepFun_zmod_six :
    Nontrivial (ZMod 6) ∧
      IsStepFun 6 (setRealWeight (gcdStratum 6 2)) ∧
      dftReal 6 (setRealWeight (gcdStratum 6 2)) 1 = -1 ∧
      ¬ IsStepFun 6 (setRealWeight ({1} : Finset (ZMod 6))) := by
  refine ⟨ZMod.nontrivial_iff.mpr (by decide), isStepFun_setRealWeight_gcdStratum 6 2, ?_, ?_⟩
  · have h2 : (2 : ℕ) ∣ 6 := by decide
    rw [dftReal_apply, dft_gcdStratum_eq_ramanujanSum h2 1,
      ZMod.val_one'' (by decide : (6 : ℕ) ≠ 1)]
    have hram : PaperLib.Nat.ramanujanSum (6 / 2) 1 = -1 := by
      rw [show 6 / 2 = 3 from rfl, PaperLib.Nat.ramanujanSum_one_right,
        ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    rw [hram]
    simp
  · intro hstep
    have hgcd : Nat.gcd (1 : ZMod 6).val 6 = Nat.gcd (5 : ZMod 6).val 6 := by decide
    have heq := hstep hgcd
    have h1 : setRealWeight ({1} : Finset (ZMod 6)) 1 = 1 := by
      rw [setRealWeight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self 1) h)]
    have h5 : setRealWeight ({1} : Finset (ZMod 6)) 5 = 0 := by
      rw [setRealWeight_apply, ite_eq_right_iff.mpr (fun h ↦
        absurd (Finset.mem_singleton.mp h) (by decide : (5 : ZMod 6) ≠ 1))]
    rw [h1, h5] at heq
    exact one_ne_zero heq

end Witnesses

end ZMod
