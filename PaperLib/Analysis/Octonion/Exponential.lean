module

public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Analysis.CayleyDickson.Quaternion

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# The Exponential Map on the Real Octonions

This module develops left-iterated natural powers, the imaginary unit $6$-sphere, complex slice
embeddings, and the exponential series on the real division octonions
$\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$.

1. **Power-associativity and natural powers (`TauCeti.DivisionOctonionReal.pow`)**:
   Left-iterated powers $x^n$ defined by $x^0 = 1$ and $x^{n+1} = x^n \cdot x$, power-associativity
   $x^{m+n} = x^m x^n$ via Artin's theorem, commutativity of powers $x^m x^n = x^n x^m$,
   multiplicativity of the norm $\|x^n\| = \|x\|^n$, conjugation compatibility
   $\overline{x^n} = \bar{x}^n$, and closed-form even/odd powers of imaginary octonions.
2. **Imaginary unit $6$-sphere (`TauCeti.DivisionOctonionReal.imaginaryUnitSphere`)**:
   $\mathbb{S}_{\mathbb{O}} = \{U \in \mathrm{Im}\,\mathbb{O} \mid \|U\| = 1\}$, its algebraic
   characterization $U \in \mathbb{S}_{\mathbb{O}} \iff U^2 = -1$, compactness, nonemptiness, and
   concrete witnesses $\mathbf{i}, \mathbf{j}, \ell$.
3. **Complex slice embeddings (`TauCeti.DivisionOctonionReal.sliceEmbed`)**:
   $\iota_U(x + i y) = x \cdot 1 + y U$ as a continuous $\mathbb{R}$-linear map
   (`sliceEmbedCLM`), and for $U \in \mathbb{S}_{\mathbb{O}}$ as a linear isometry
   (`sliceLinearIsometry`) preserving multiplication, powers, and conjugation.
4. **Octonionic exponential (`TauCeti.DivisionOctonionReal.exp`)**:
   $\exp(x) = \sum_{n=0}^{\infty} \frac{1}{n!} x^n$, summability, slice equivariance
   $\exp(\iota_U(z)) = \iota_U(\exp z)$, closed-form Euler--De Moivre formula on imaginary and
   general octonions, norm identity $\|\exp(x)\| = e^{\mathrm{Re}(x)}$, fixed-point
   characterization, nonexistence of real fixed points, and Euler's identity $\exp(\pi U) = -1$.

## Main declarations

- `TauCeti.DivisionOctonionReal.pow`: left-iterated natural powers on `DivisionOctonionReal`.
- `TauCeti.DivisionOctonionReal.imaginaryUnitSphere`: the unit $6$-sphere of imaginary octonions.
- `TauCeti.DivisionOctonionReal.sliceEmbed`, `TauCeti.DivisionOctonionReal.sliceEmbedCLM`,
  `TauCeti.DivisionOctonionReal.sliceLinearIsometry`: complex slice embeddings into
  `DivisionOctonionReal`.
- `TauCeti.DivisionOctonionReal.exp`: the octonionic exponential series
  $\sum_{n=0}^{\infty} (n!)^{-1} x^n$.
- `TauCeti.DivisionOctonionReal.exp_sliceEmbed`: slice equivariance of `exp`.
- `TauCeti.DivisionOctonionReal.exp_eq`: closed-form formula for `exp` on `DivisionOctonionReal`.
- `TauCeti.DivisionOctonionReal.norm_exp`: norm identity `‖exp x‖ = Real.exp x.fst.re`.
- `TauCeti.DivisionOctonionReal.exp_fixedPt_iff`: fixed-point characterization of `exp`.

## References

* Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*,
  arXiv:2606.01668 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat Quaternion RealInnerProductSpace

namespace TauCeti

namespace DivisionOctonionReal

open CayleyDickson

/-! ### 1. Left-iterated natural powers and power-associativity -/

section Pow

/-- Left-iterated natural powers $x^n$ on `DivisionOctonionReal`, defined by
$x^0 = 1$ and $x^{n+1} = x^n \cdot x$. -/
def pow (x : DivisionOctonionReal) (n : ℕ) : DivisionOctonionReal :=
  Nat.rec 1 (fun _ acc ↦ acc * x) n

/-- Definitional unfolding of `DivisionOctonionReal.pow`. -/
theorem pow_def (x : DivisionOctonionReal) (n : ℕ) :
    pow x n = Nat.rec 1 (fun _ acc ↦ acc * x) n :=
  rfl

/-- Zeroth power: $x^0 = 1$. -/
@[simp, grind =]
theorem pow_zero (x : DivisionOctonionReal) : pow x 0 = 1 :=
  rfl

/-- First power: $x^1 = x$. -/
@[grind =]
theorem pow_one (x : DivisionOctonionReal) : pow x 1 = x :=
  one_mul x

/-- Left-iterated successor power: $x^{n+1} = x^n \cdot x$. -/
@[simp, grind =]
theorem pow_succ (x : DivisionOctonionReal) (n : ℕ) : pow x (n + 1) = pow x n * x :=
  rfl

/-- Second power: $x^2 = x \cdot x$. -/
theorem pow_two (x : DivisionOctonionReal) : pow x 2 = x * x := by
  rw [pow_succ, pow_one]

/-- Right-iterated successor power: $x^{n+1} = x \cdot x^n$, proved by induction using the
flexible law. -/
theorem pow_succ' (x : DivisionOctonionReal) (n : ℕ) : pow x (n + 1) = x * pow x n := by
  induction n with
  | zero => rw [pow_one, pow_zero, mul_one]
  | succ n ih =>
    calc pow x (n + 2) = pow x (n + 1) * x := pow_succ x (n + 1)
      _ = (x * pow x n) * x := by rw [ih]
      _ = x * (pow x n * x) := flexible x (pow x n)
      _ = x * pow x (n + 1) := by rw [← pow_succ]

private theorem pow_mem_adjoin (x : DivisionOctonionReal) (n : ℕ) :
    pow x n ∈ NonUnitalAlgebra.adjoin ℝ ({1, x, x} : Set DivisionOctonionReal) := by
  induction n with
  | zero => exact NonUnitalAlgebra.subset_adjoin ℝ (by simp)
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem ih (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

/-- Power-associativity on `DivisionOctonionReal`: $x^{m+n} = x^m \cdot x^n$, via Artin's theorem
on the subalgebra generated by $1$ and $x$. -/
theorem pow_add (x : DivisionOctonionReal) (m n : ℕ) : pow x (m + n) = pow x m * pow x n := by
  induction n with
  | zero => rw [add_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [← add_assoc, pow_succ, ih, pow_succ]
    exact mul_assoc_of_mem_adjoin (pow_mem_adjoin x m) (pow_mem_adjoin x n)
      (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

/-- Multiplicative exponent law: $x^{mn} = (x^m)^n$. -/
theorem pow_mul (x : DivisionOctonionReal) (m n : ℕ) : pow x (m * n) = pow (pow x m) n := by
  induction n with
  | zero => rw [mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

/-- Powers of the same octonion commute: $x^m \cdot x^n = x^n \cdot x^m$. -/
theorem pow_comm (x : DivisionOctonionReal) (m n : ℕ) :
    pow x m * pow x n = pow x n * pow x m := by
  rw [← pow_add, ← pow_add, add_comm]

/-- Norm of a natural power: $\|x^n\| = \|x\|^n$. -/
@[simp]
theorem norm_pow (x : DivisionOctonionReal) (n : ℕ) : ‖pow x n‖ = ‖x‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_mul, ih, _root_.pow_succ]

/-- Conjugation commutes with natural powers: $\overline{x^n} = \bar{x}^n$. -/
@[simp]
theorem star_pow (x : DivisionOctonionReal) (n : ℕ) : star (pow x n) = pow (star x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, star_mul, ih, ← pow_succ']

/-- Natural powers commute with real scalar multiplication: $(r x)^n = r^n x^n$. -/
theorem pow_smul (r : ℝ) (x : DivisionOctonionReal) (n : ℕ) :
    pow (r • x) n = r ^ n • pow x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, _root_.pow_succ]

/-- Natural powers of `1` equal `1`. -/
@[simp]
theorem pow_one_base (n : ℕ) : pow (1 : DivisionOctonionReal) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mul_one]

/-- Natural powers of real scalar multiples of `1`: $(r \cdot 1)^n = r^n \cdot 1$. -/
theorem pow_smul_one (r : ℝ) (n : ℕ) :
    pow (r • (1 : DivisionOctonionReal)) n = r ^ n • (1 : DivisionOctonionReal) := by
  rw [pow_smul, pow_one_base]

/-- Natural powers of `0` with positive exponent vanish. -/
theorem pow_zero_succ (n : ℕ) : pow (0 : DivisionOctonionReal) (n + 1) = 0 := by
  rw [pow_succ, mul_zero]

/-- Square of an imaginary octonion: $v^2 = -\|v\|^2 \cdot 1$ for
$v \in \mathrm{Im}\,\mathbb{O}$. -/
theorem pow_two_of_mem_imaginary {v : DivisionOctonionReal} (hv : v ∈ CayleyDickson.imaginary ℝ) :
    pow v 2 = -(‖v‖ ^ 2) • (1 : DivisionOctonionReal) := by
  rw [pow_two, mul_self, mem_imaginary.mp hv, zero_smul, zero_sub, ← norm_sq_eq_normSq, neg_smul]

/-- Even powers of an imaginary octonion: $v^{2n} = (-1)^n \|v\|^{2n} \cdot 1$ for
$v \in \mathrm{Im}\,\mathbb{O}$. -/
theorem pow_even_of_mem_imaginary {v : DivisionOctonionReal}
    (hv : v ∈ CayleyDickson.imaginary ℝ) (n : ℕ) :
    pow v (2 * n) = ((-1 : ℝ) ^ n * ‖v‖ ^ (2 * n)) • (1 : DivisionOctonionReal) := by
  rw [pow_mul, pow_two_of_mem_imaginary hv, pow_smul_one]
  congr 1
  rw [neg_eq_neg_one_mul, mul_pow, _root_.pow_mul]

/-- Odd powers of an imaginary octonion: $v^{2n+1} = (-1)^n \|v\|^{2n} \cdot v$ for
$v \in \mathrm{Im}\,\mathbb{O}$. -/
theorem pow_odd_of_mem_imaginary {v : DivisionOctonionReal}
    (hv : v ∈ CayleyDickson.imaginary ℝ) (n : ℕ) :
    pow v (2 * n + 1) = ((-1 : ℝ) ^ n * ‖v‖ ^ (2 * n)) • v := by
  rw [pow_succ, pow_even_of_mem_imaginary hv n, smul_mul_assoc, one_mul]

end Pow

/-! ### 2. Imaginary unit $6$-sphere -/

section ImaginaryUnitSphere

/-- The $6$-sphere $\mathbb{S}_{\mathbb{O}} = \{U \in \mathrm{Im}\,\mathbb{O} \mid \|U\| = 1\}$
of unit purely imaginary real octonions. -/
def imaginaryUnitSphere : Set DivisionOctonionReal :=
  {U | U ∈ CayleyDickson.imaginary ℝ ∧ ‖U‖ = 1}

/-- Definitional unfolding of `DivisionOctonionReal.imaginaryUnitSphere`. -/
theorem imaginaryUnitSphere_def :
    imaginaryUnitSphere = {U | U ∈ CayleyDickson.imaginary ℝ ∧ ‖U‖ = 1} :=
  rfl

/-- Membership in $\mathbb{S}_{\mathbb{O}}$: $U \in \mathbb{S}_{\mathbb{O}}$ iff
$U \in \mathrm{Im}\,\mathbb{O}$ and $\|U\| = 1$. -/
@[grind =]
theorem mem_imaginaryUnitSphere_iff {U : DivisionOctonionReal} :
    U ∈ imaginaryUnitSphere ↔ U ∈ CayleyDickson.imaginary ℝ ∧ ‖U‖ = 1 :=
  Iff.rfl

/-- Membership in $\mathbb{S}_{\mathbb{O}}$ in terms of the real part:
$U \in \mathbb{S}_{\mathbb{O}}$ iff $\mathrm{Re}(U) = 0$ and $\|U\| = 1$. -/
@[simp, grind =]
theorem mem_imaginaryUnitSphere_iff_re {U : DivisionOctonionReal} :
    U ∈ imaginaryUnitSphere ↔ U.fst.re = 0 ∧ ‖U‖ = 1 := by
  rw [mem_imaginaryUnitSphere_iff, mem_imaginary_iff_re]

/-- An octonion $U$ belongs to $\mathbb{S}_{\mathbb{O}}$ if and only if $U \cdot U = -1$. -/
theorem mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one {U : DivisionOctonionReal} :
    U ∈ imaginaryUnitSphere ↔ U * U = -1 := by
  constructor
  · rintro ⟨hIm, hnorm⟩
    rw [← pow_two, pow_two_of_mem_imaginary hIm, hnorm, one_pow, neg_smul, one_smul]
  · intro hsq
    have hnorm2 : ‖U‖ ^ 2 = 1 := by
      rw [sq, ← norm_mul, hsq, norm_neg, norm_one]
    have hnorm : ‖U‖ = 1 :=
      (sq_eq_one_iff.mp hnorm2).resolve_right fun hneg ↦ by linarith [norm_nonneg U]
    have hnsq : normSq U = 1 := by rw [← norm_sq_eq_normSq, hnorm, one_pow]
    have hsmul : trace U • U = 0 := by
      have h := mul_self U
      rw [hsq, hnsq, one_smul] at h
      have h' := congrArg (· + (1 : DivisionOctonionReal)) h
      simpa using h'.symm
    have hU0 : U ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    exact ⟨mem_imaginary.mpr ((smul_eq_zero.mp hsmul).resolve_right hU0), hnorm⟩

/-- Every $U \in \mathbb{S}_{\mathbb{O}}$ is imaginary. -/
theorem mem_imaginary_of_mem_imaginaryUnitSphere {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) : U ∈ CayleyDickson.imaginary ℝ :=
  hU.1

/-- Every $U \in \mathbb{S}_{\mathbb{O}}$ has unit norm. -/
theorem norm_eq_one_of_mem_imaginaryUnitSphere {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) : ‖U‖ = 1 :=
  hU.2

/-- Every $U \in \mathbb{S}_{\mathbb{O}}$ is nonzero. -/
theorem ne_zero_of_mem_imaginaryUnitSphere {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) : U ≠ 0 :=
  fun h0 ↦ by simp [h0] at hU

/-- Every $U \in \mathbb{S}_{\mathbb{O}}$ satisfies $U \cdot U = -1$. -/
theorem mul_self_eq_neg_one_of_mem_imaginaryUnitSphere {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) : U * U = -1 :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mp hU

/-- Every $U \in \mathbb{S}_{\mathbb{O}}$ is negated by octonion conjugation: $\bar{U} = -U$. -/
theorem star_eq_neg_of_mem_imaginaryUnitSphere {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) : star U = -U :=
  mem_imaginary_iff_star_eq_neg.mp hU.1

/-- The standard quaternion imaginary unit
$\mathbf{i} = \langle \langle 0, 1, 0, 0 \rangle, 0 \rangle$ belongs to $\mathbb{S}_{\mathbb{O}}$.
-/
theorem imI_mem_imaginaryUnitSphere :
    (⟨⟨0, 1, 0, 0⟩, 0⟩ : DivisionOctonionReal) ∈ imaginaryUnitSphere :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mpr (by ext <;> simp)

/-- The standard quaternion imaginary unit
$\mathbf{j} = \langle \langle 0, 0, 1, 0 \rangle, 0 \rangle$ belongs to $\mathbb{S}_{\mathbb{O}}$.
-/
theorem imJ_mem_imaginaryUnitSphere :
    (⟨⟨0, 0, 1, 0⟩, 0⟩ : DivisionOctonionReal) ∈ imaginaryUnitSphere :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mpr (by ext <;> simp)

/-- The Cayley--Dickson doubling unit $\ell = \langle 0, 1 \rangle$ belongs to
$\mathbb{S}_{\mathbb{O}}$. -/
theorem doublingUnit_mem_imaginaryUnitSphere :
    (⟨0, 1⟩ : DivisionOctonionReal) ∈ imaginaryUnitSphere :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mpr (by ext <;> simp)

/-- The imaginary unit $6$-sphere $\mathbb{S}_{\mathbb{O}}$ is nonempty. -/
theorem nonempty_imaginaryUnitSphere : imaginaryUnitSphere.Nonempty :=
  ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, imI_mem_imaginaryUnitSphere⟩

/-- The imaginary unit $6$-sphere $\mathbb{S}_{\mathbb{O}}$ is closed in `DivisionOctonionReal`. -/
theorem isClosed_imaginaryUnitSphere : IsClosed imaginaryUnitSphere := by
  have htr : Continuous (trace : DivisionOctonionReal →ₗ[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap (trace : DivisionOctonionReal →ₗ[ℝ] ℝ)).continuous
  have heq : imaginaryUnitSphere =
      {U : DivisionOctonionReal | trace U = 0} ∩ {U : DivisionOctonionReal | ‖U‖ = 1} := by
    ext U
    simp
  rw [heq]
  exact (isClosed_eq htr continuous_const).inter (isClosed_eq continuous_norm continuous_const)

/-- The imaginary unit $6$-sphere $\mathbb{S}_{\mathbb{O}}$ is compact in
`DivisionOctonionReal`. -/
theorem isCompact_imaginaryUnitSphere : IsCompact imaginaryUnitSphere :=
  (isCompact_closedBall (0 : DivisionOctonionReal) 1).of_isClosed_subset
    isClosed_imaginaryUnitSphere
    fun _ hU ↦ by simp [Metric.mem_closedBall, dist_zero_right, hU.2]

end ImaginaryUnitSphere

/-! ### 3. Complex slice embeddings -/

section SliceEmbed

/-- For an octonion $U \in \mathbb{O}$, the real-linear slice map
$\iota_U : \mathbb{C} \to \mathbb{O}$ defined by $\iota_U(z) = \mathrm{Re}(z) \cdot 1 +
\mathrm{Im}(z) U$. When $U \in \mathbb{S}_{\mathbb{O}}$, $\iota_U$ is an isometric
$*$-homomorphism onto the complex slice $\mathbb{C}_U = \mathbb{R} \oplus \mathbb{R} U$. -/
def sliceEmbed (U : DivisionOctonionReal) (z : ℂ) : DivisionOctonionReal :=
  z.re • (1 : DivisionOctonionReal) + z.im • U

/-- Definitional unfolding of `DivisionOctonionReal.sliceEmbed`. -/
theorem sliceEmbed_def (U : DivisionOctonionReal) (z : ℂ) :
    sliceEmbed U z = z.re • (1 : DivisionOctonionReal) + z.im • U :=
  rfl

/-- For every $U \in \mathbb{O}$, $\iota_U(0) = 0$. -/
@[simp, grind =]
theorem sliceEmbed_zero (U : DivisionOctonionReal) : sliceEmbed U 0 = 0 := by
  simp [sliceEmbed_def]

/-- For every $U \in \mathbb{O}$, $\iota_U(1) = 1$. -/
@[simp, grind =]
theorem sliceEmbed_one (U : DivisionOctonionReal) : sliceEmbed U 1 = 1 := by
  simp [sliceEmbed_def]

/-- For every $U \in \mathbb{O}$ and $r \in \mathbb{R}$, $\iota_U(r) = r \cdot 1$. -/
@[simp, grind =]
theorem sliceEmbed_ofReal (U : DivisionOctonionReal) (r : ℝ) :
    sliceEmbed U r = r • (1 : DivisionOctonionReal) := by
  simp [sliceEmbed_def]

/-- For every $U \in \mathbb{O}$, $\iota_U(i) = U$. -/
@[simp, grind =]
theorem sliceEmbed_I (U : DivisionOctonionReal) : sliceEmbed U Complex.I = U := by
  simp [sliceEmbed_def]

/-- For every $U \in \mathbb{O}$, $\iota_U$ preserves addition. -/
theorem sliceEmbed_add (U : DivisionOctonionReal) (z w : ℂ) :
    sliceEmbed U (z + w) = sliceEmbed U z + sliceEmbed U w := by
  simp only [sliceEmbed_def, Complex.add_re, Complex.add_im, add_smul]
  abel

/-- For every $U \in \mathbb{O}$, $\iota_U$ preserves subtraction. -/
theorem sliceEmbed_sub (U : DivisionOctonionReal) (z w : ℂ) :
    sliceEmbed U (z - w) = sliceEmbed U z - sliceEmbed U w := by
  simp only [sliceEmbed_def, Complex.sub_re, Complex.sub_im, sub_smul]
  abel

/-- For every $U \in \mathbb{O}$, $\iota_U$ commutes with negation. -/
theorem sliceEmbed_neg (U : DivisionOctonionReal) (z : ℂ) :
    sliceEmbed U (-z) = -sliceEmbed U z := by
  simp only [sliceEmbed_def, Complex.neg_re, Complex.neg_im, neg_smul]
  abel

/-- For every $U \in \mathbb{O}$, $\iota_U$ is $\mathbb{R}$-homogeneous. -/
theorem sliceEmbed_smul (U : DivisionOctonionReal) (r : ℝ) (z : ℂ) :
    sliceEmbed U (r • z) = r • sliceEmbed U z := by
  simp only [sliceEmbed_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, smul_add, smul_smul]

/-- The slice map $\iota_U : \mathbb{C} \to \mathbb{O}$ bundled as a continuous $\mathbb{R}$-linear
map. -/
noncomputable def sliceEmbedCLM (U : DivisionOctonionReal) : ℂ →L[ℝ] DivisionOctonionReal :=
  Complex.reCLM.smulRight (1 : DivisionOctonionReal) + Complex.imCLM.smulRight U

/-- Evaluation of `DivisionOctonionReal.sliceEmbedCLM U` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem sliceEmbedCLM_apply (U : DivisionOctonionReal) (z : ℂ) :
    sliceEmbedCLM U z = sliceEmbed U z := by
  simp [sliceEmbedCLM, sliceEmbed_def]

/-- For every $U \in \mathbb{O}$, the slice map $\iota_U : \mathbb{C} \to \mathbb{O}$ is
continuous. -/
@[continuity, fun_prop]
theorem continuous_sliceEmbed (U : DivisionOctonionReal) : Continuous (sliceEmbed U) := by
  have h : sliceEmbed U = ⇑(sliceEmbedCLM U) := funext fun z ↦ (sliceEmbedCLM_apply U z).symm
  rw [h]
  exact (sliceEmbedCLM U).continuous

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the real part of $\iota_U(z)$ equals $\mathrm{Re}(z)$. -/
theorem re_sliceEmbed {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) (z : ℂ) :
    (sliceEmbed U z).fst.re = z.re := by
  simp [sliceEmbed_def, mem_imaginary_iff_re.mp hU.1]

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the slice embedding $\iota_U : \mathbb{C} \to \mathbb{O}$
is isometric. -/
theorem norm_sliceEmbed {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) (z : ℂ) :
    ‖sliceEmbed U z‖ = ‖z‖ := by
  have hIm : z.im • U ∈ CayleyDickson.imaginary ℝ := Submodule.smul_mem _ _ hU.1
  have hreU : U.fst.re = 0 := mem_imaginary_iff_re.mp hU.1
  have hcross : imaginaryForm (z.re • (1 : DivisionOctonionReal)) (z.im • U) = 0 := by
    rw [imaginaryForm_apply, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_fst,
      Quaternion.re_smul, hreU, smul_zero, neg_zero]
  have hsq : ‖sliceEmbed U z‖ ^ 2 = ‖z‖ ^ 2 := by
    calc ‖sliceEmbed U z‖ ^ 2
        = normSq (z.re • (1 : DivisionOctonionReal) + z.im • U) := by
          rw [norm_sq_eq_normSq, sliceEmbed_def]
      _ = normSq (z.re • (1 : DivisionOctonionReal)) + normSq (z.im • U) +
          2 * imaginaryForm (z.re • (1 : DivisionOctonionReal)) (z.im • U) :=
          normSq_add_of_mem _ hIm
      _ = z.re ^ 2 + z.im ^ 2 := by
          rw [hcross, mul_zero, add_zero, normSq_smul, normSq_smul, map_one, mul_one,
            ← norm_sq_eq_normSq, hU.2, one_pow, mul_one]
      _ = ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, $\iota_U : \mathbb{C} \to \mathbb{O}$ bundled as an
$\mathbb{R}$-linear isometry. -/
noncomputable def sliceLinearIsometry {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) : ℂ →ₗᵢ[ℝ] DivisionOctonionReal where
  toLinearMap := (sliceEmbedCLM U).toLinearMap
  norm_map' z := by simpa using norm_sliceEmbed hU z

/-- Evaluation of `DivisionOctonionReal.sliceLinearIsometry hU` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem sliceLinearIsometry_apply {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere)
    (z : ℂ) :
    sliceLinearIsometry hU z = sliceEmbed U z :=
  sliceEmbedCLM_apply U z

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the slice embedding $\iota_U$ is multiplicative. -/
theorem sliceEmbed_mul {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) (z w : ℂ) :
    sliceEmbed U (z * w) = sliceEmbed U z * sliceEmbed U w := by
  have hUU : U * U = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hU
  simp only [sliceEmbed_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hUU, smul_neg, Complex.mul_re, Complex.mul_im]
  module

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the slice embedding $\iota_U$ preserves natural-number
powers. -/
theorem sliceEmbed_pow {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere)
    (z : ℂ) (n : ℕ) :
    sliceEmbed U (z ^ n) = pow (sliceEmbed U z) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ, pow_succ, sliceEmbed_mul hU, ih]

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the slice embedding $\iota_U$ intertwines complex and
octonion conjugation. -/
theorem star_sliceEmbed {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) (z : ℂ) :
    star (sliceEmbed U z) = sliceEmbed U (star z) := by
  simp only [sliceEmbed_def, star_add, CayleyDickson.star_smul, star_one,
    star_eq_neg_of_mem_imaginaryUnitSphere hU, smul_neg, Complex.star_def, Complex.conj_re,
    Complex.conj_im, neg_smul]

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the slice embedding $\iota_U$ is injective (iff form). -/
theorem sliceEmbed_inj {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) {z w : ℂ} :
    sliceEmbed U z = sliceEmbed U w ↔ z = w := by
  constructor
  · intro hzw
    have hsub : sliceEmbed U (z - w) = 0 := by rw [sliceEmbed_sub, hzw, sub_self]
    have hnorm : ‖z - w‖ = 0 := by rw [← norm_sliceEmbed hU, hsub, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    rfl

/-- For $U \in \mathbb{S}_{\mathbb{O}}$, the slice embedding $\iota_U$ is injective. -/
theorem sliceEmbed_injective {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) :
    Function.Injective (sliceEmbed U) :=
  fun _ _ h ↦ (sliceEmbed_inj hU).mp h

/-- Every octonion $s \cdot 1 + v$ with $s \in \mathbb{R}$ and $v \in \mathrm{Im}\,\mathbb{O}$
lies in a complex slice $\iota_U(\mathbb{C})$ for some $U \in \mathbb{S}_{\mathbb{O}}$,
realized at $s + i \|v\|$. -/
theorem exists_mem_imaginaryUnitSphere_sliceEmbed_add (s : ℝ)
    {v : DivisionOctonionReal} (hv : v ∈ CayleyDickson.imaginary ℝ) :
    ∃ U ∈ imaginaryUnitSphere, sliceEmbed U ⟨s, ‖v‖⟩ = s • (1 : DivisionOctonionReal) + v := by
  by_cases hv0 : v = 0
  · refine ⟨⟨⟨0, 1, 0, 0⟩, 0⟩, imI_mem_imaginaryUnitSphere, ?_⟩
    simp [sliceEmbed_def, hv0]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨‖v‖⁻¹ • v, ⟨Submodule.smul_mem _ _ hv, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · simp only [sliceEmbed_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end SliceEmbed

/-! ### 4. The octonionic exponential and closed form -/

section Exp

/-- The octonionic exponential map $\exp : \mathbb{O} \to \mathbb{O}$, defined by the convergent
power series $\exp(x) = \sum_{n=0}^{\infty} \frac{1}{n!} x^n$. -/
noncomputable def exp (x : DivisionOctonionReal) : DivisionOctonionReal :=
  ∑' n : ℕ, ((n ! : ℝ)⁻¹) • pow x n

/-- Definitional unfolding of `DivisionOctonionReal.exp`. -/
theorem exp_def (x : DivisionOctonionReal) :
    exp x = ∑' n : ℕ, ((n ! : ℝ)⁻¹) • pow x n :=
  rfl

/-- The octonionic exponential series is absolutely convergent (hence summable) at every
$x \in \mathbb{O}$. -/
theorem summable_expSeries (x : DivisionOctonionReal) :
    Summable fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • pow x n := by
  refine Summable.of_norm ?_
  have hnorm : (fun n : ℕ ↦ ‖((n ! : ℝ)⁻¹) • pow x n‖) = fun n : ℕ ↦ ‖x‖ ^ n / (n ! : ℝ) := by
    ext n
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      div_eq_inv_mul]
  rw [hnorm]
  exact Real.summable_pow_div_factorial ‖x‖

/-- The octonionic exponential series sums to `exp x`. -/
theorem hasSum_expSeries (x : DivisionOctonionReal) :
    HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • pow x n) (exp x) :=
  (summable_expSeries x).hasSum

/-- Exponential of zero: $\exp(0) = 1$. -/
@[simp]
theorem exp_zero : exp (0 : DivisionOctonionReal) = 1 := by
  rw [exp_def]
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans (by simp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_zero_succ, smul_zero]

/-- Exponential of a real scalar multiple of `1`: $\exp(s \cdot 1) = e^s \cdot 1$. -/
theorem exp_smul_one (s : ℝ) :
    exp (s • (1 : DivisionOctonionReal)) = Real.exp s • (1 : DivisionOctonionReal) := by
  have hs : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • s ^ n) (Real.exp s) := by
    have h := NormedSpace.expSeries_div_hasSum_exp s
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [div_eq_inv_mul] using h
  have hoct :
      HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • pow (s • (1 : DivisionOctonionReal)) n)
        (Real.exp s • (1 : DivisionOctonionReal)) := by
    simpa only [pow_smul_one, smul_smul, smul_eq_mul] using
      hs.smul_const (1 : DivisionOctonionReal)
  exact hoct.tsum_eq

/-- Slice equivariance of `exp`: for every $U \in \mathbb{S}_{\mathbb{O}}$ and $z \in \mathbb{C}$,
$\exp(\iota_U(z)) = \iota_U(\exp_{\mathbb{C}}(z))$. -/
theorem exp_sliceEmbed {U : DivisionOctonionReal} (hU : U ∈ imaginaryUnitSphere) (z : ℂ) :
    exp (sliceEmbed U z) = sliceEmbed U (Complex.exp z) := by
  have hz : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • z ^ n) (Complex.exp z) := by
    have h := NormedSpace.expSeries_div_hasSum_exp z
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun fun n ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
  refine HasSum.tsum_eq ?_
  have h := hz.map (sliceEmbedCLM U) (sliceEmbedCLM U).continuous
  refine h.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [sliceEmbedCLM_apply, sliceEmbed_smul, sliceEmbed_pow hU]

/-- Closed-form exponential on elements of the form $s \cdot 1 + v$ with $s \in \mathbb{R}$ and
$v \in \mathrm{Im}\,\mathbb{O}$:
$\exp(s \cdot 1 + v) = e^s (\cos \|v\| \cdot 1 + \frac{\sin \|v\|}{\|v\|} v)$. -/
theorem exp_eq_of_mem_imaginary (s : ℝ) {v : DivisionOctonionReal}
    (hv : v ∈ CayleyDickson.imaginary ℝ) :
    exp (s • (1 : DivisionOctonionReal) + v) =
      Real.exp s • (Real.cos ‖v‖ • (1 : DivisionOctonionReal) +
        (Real.sin ‖v‖ / ‖v‖) • v) := by
  by_cases hv0 : v = 0
  · simp [hv0, exp_smul_one]
  · obtain ⟨U, hU, hEq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add s hv
    have hnorm0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hUvec : ‖v‖ • U = v := by
      have h := hEq
      rw [sliceEmbed_def] at h
      exact add_left_cancel h
    rw [← hEq, exp_sliceEmbed hU]
    have hre : (Complex.exp ⟨s, ‖v‖⟩).re = Real.exp s * Real.cos ‖v‖ := by
      simp [Complex.exp_re]
    have him : (Complex.exp ⟨s, ‖v‖⟩).im = Real.exp s * Real.sin ‖v‖ := by
      simp [Complex.exp_im]
    rw [sliceEmbed_def, hre, him, smul_add, smul_smul]
    congr 1
    calc (Real.exp s * Real.sin ‖v‖) • U
        = (Real.exp s * (Real.sin ‖v‖ / ‖v‖)) • (‖v‖ • U) := by
          rw [smul_smul, mul_assoc, div_mul_cancel₀ _ hnorm0]
      _ = Real.exp s • ((Real.sin ‖v‖ / ‖v‖) • v) := by
          rw [hUvec, smul_smul]

/-- Closed-form exponential on imaginary octonions $v \in \mathrm{Im}\,\mathbb{O}$:
$\exp(v) = \cos \|v\| \cdot 1 + \frac{\sin \|v\|}{\|v\|} v$. -/
theorem exp_of_mem_imaginary {v : DivisionOctonionReal} (hv : v ∈ CayleyDickson.imaginary ℝ) :
    exp v = Real.cos ‖v‖ • (1 : DivisionOctonionReal) + (Real.sin ‖v‖ / ‖v‖) • v := by
  simpa using exp_eq_of_mem_imaginary 0 hv

/-- The purely imaginary part $x - \mathrm{Re}(x) \cdot 1$ of any octonion belongs to
$\mathrm{Im}\,\mathbb{O}$. -/
theorem sub_re_smul_one_mem_imaginary (x : DivisionOctonionReal) :
    x - x.fst.re • (1 : DivisionOctonionReal) ∈ CayleyDickson.imaginary ℝ := by
  rw [mem_imaginary_iff_re, sub_fst, smul_fst, Quaternion.re_sub, Quaternion.re_smul, one_fst,
    Quaternion.re_one, smul_eq_mul, mul_one, sub_self]

/-- General closed-form formula for the octonionic exponential at an arbitrary octonion $x$:
$\exp(x) = e^{\mathrm{Re}(x)} (\cos \|v\| \cdot 1 + \frac{\sin \|v\|}{\|v\|} v)$ where
$v = x - \mathrm{Re}(x) \cdot 1$. -/
theorem exp_eq (x : DivisionOctonionReal) :
    exp x = Real.exp x.fst.re •
      (Real.cos ‖x - x.fst.re • (1 : DivisionOctonionReal)‖ • (1 : DivisionOctonionReal) +
        (Real.sin ‖x - x.fst.re • (1 : DivisionOctonionReal)‖ /
          ‖x - x.fst.re • (1 : DivisionOctonionReal)‖) •
          (x - x.fst.re • (1 : DivisionOctonionReal))) := by
  have h := exp_eq_of_mem_imaginary x.fst.re (sub_re_smul_one_mem_imaginary x)
  rwa [add_sub_cancel] at h

private lemma exists_sliceEmbed_eq (x : DivisionOctonionReal) :
    ∃ U ∈ imaginaryUnitSphere, ∃ z : ℂ, x = sliceEmbed U z := by
  obtain ⟨U, hU, hEq⟩ :=
    exists_mem_imaginaryUnitSphere_sliceEmbed_add x.fst.re (sub_re_smul_one_mem_imaginary x)
  rw [add_sub_cancel] at hEq
  exact ⟨U, hU, _, hEq.symm⟩

/-- Norm of the octonionic exponential: $\|\exp(x)\| = e^{\mathrm{Re}(x)}$. -/
@[simp]
theorem norm_exp (x : DivisionOctonionReal) : ‖exp x‖ = Real.exp x.fst.re := by
  obtain ⟨U, hU, z, rfl⟩ := exists_sliceEmbed_eq x
  rw [exp_sliceEmbed hU, norm_sliceEmbed hU, Complex.norm_exp, re_sliceEmbed hU]

/-- Real part of the octonionic exponential:
$\mathrm{Re}(\exp(x)) = e^{\mathrm{Re}(x)} \cos \|x - \mathrm{Re}(x) \cdot 1\|$. -/
theorem re_exp (x : DivisionOctonionReal) :
    (exp x).fst.re =
      Real.exp x.fst.re * Real.cos ‖x - x.fst.re • (1 : DivisionOctonionReal)‖ := by
  rw [exp_eq]
  simp

/-- Conjugation commutes with the octonionic exponential: $\overline{\exp(x)} = \exp(\bar{x})$. -/
theorem star_exp (x : DivisionOctonionReal) : star (exp x) = exp (star x) := by
  have h := (hasSum_expSeries x).star
  have heq :
      (fun n : ℕ ↦ star (((n ! : ℝ)⁻¹) • pow x n)) =
        fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • pow (star x) n := by
    funext n
    rw [CayleyDickson.star_smul, star_pow]
  rw [heq] at h
  exact h.tsum_eq.symm

/-- Every octonionic exponential $\exp(x)$ has explicit right inverse $\exp(-x)$. -/
@[simp]
theorem exp_mul_exp_neg (x : DivisionOctonionReal) : exp x * exp (-x) = 1 := by
  obtain ⟨U, hU, z, rfl⟩ := exists_sliceEmbed_eq x
  rw [← sliceEmbed_neg, exp_sliceEmbed hU, exp_sliceEmbed hU, ← sliceEmbed_mul hU,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, sliceEmbed_one]

/-- Every octonionic exponential $\exp(x)$ has explicit left inverse $\exp(-x)$. -/
@[simp]
theorem exp_neg_mul_exp (x : DivisionOctonionReal) : exp (-x) * exp x = 1 := by
  obtain ⟨U, hU, z, rfl⟩ := exists_sliceEmbed_eq x
  rw [← sliceEmbed_neg, exp_sliceEmbed hU, exp_sliceEmbed hU, ← sliceEmbed_mul hU,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, sliceEmbed_one]

/-- Fixed-point characterization of `exp`: for $s \in \mathbb{R}$ and
$v \in \mathrm{Im}\,\mathbb{O}$, $\exp(s \cdot 1 + v) = s \cdot 1 + v$ if and only if
$v \ne 0$ and $\exp_{\mathbb{C}}(s + i \|v\|) = s + i \|v\|$. -/
theorem exp_fixedPt_iff (s : ℝ) {v : DivisionOctonionReal}
    (hv : v ∈ CayleyDickson.imaginary ℝ) :
    exp (s • (1 : DivisionOctonionReal) + v) = s • (1 : DivisionOctonionReal) + v ↔
      v ≠ 0 ∧ Complex.exp ⟨s, ‖v‖⟩ = ⟨s, ‖v‖⟩ := by
  constructor
  · intro h
    have hv0 : v ≠ 0 := by
      intro hvz
      rw [hvz, add_zero, exp_smul_one] at h
      have hs : Real.exp s = s := by
        simpa using congrArg (fun y : DivisionOctonionReal ↦ y.fst.re) h
      linarith [Real.add_one_le_exp s]
    obtain ⟨U, hU, hEq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add s hv
    refine ⟨hv0, (sliceEmbed_inj hU).mp ?_⟩
    rw [← exp_sliceEmbed hU, hEq, h]
  · rintro ⟨_, hC⟩
    obtain ⟨U, hU, hEq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_add s hv
    rw [← hEq, exp_sliceEmbed hU, hC]

/-! ### 5. Base cases and sharpness -/

/-- No real scalar multiple of `1` is a fixed point of `exp`: $s \cdot 1 \ne \exp(s \cdot 1)$
for all $s \in \mathbb{R}$. -/
theorem ne_exp_smul_one (s : ℝ) :
    s • (1 : DivisionOctonionReal) ≠ exp (s • (1 : DivisionOctonionReal)) := by
  intro h
  rw [exp_smul_one] at h
  have hs : s = Real.exp s := by
    simpa using congrArg (fun y : DivisionOctonionReal ↦ y.fst.re) h
  linarith [Real.add_one_le_exp s]

/-- Euler's identity on every imaginary unit $U \in \mathbb{S}_{\mathbb{O}}$:
$\exp(\pi U) = -1$. -/
theorem exp_pi_smul_of_mem_imaginaryUnitSphere {U : DivisionOctonionReal}
    (hU : U ∈ imaginaryUnitSphere) :
    exp (Real.pi • U) = -1 := by
  have hpi : sliceEmbed U ((Real.pi : ℂ) * Complex.I) = Real.pi • U := by
    simp [sliceEmbed_def]
  rw [← hpi, exp_sliceEmbed hU, Complex.exp_pi_mul_I, sliceEmbed_def]
  simp

end Exp

end DivisionOctonionReal

end TauCeti
