module

public import Mathlib.Analysis.Quaternion

import TauCeti.Algebra.Quaternion.ComplexSubfield

/-!
# Imaginary Unit $2$-Sphere, Complex Slice Embeddings, and Axial $2$-Spheres

This module develops the geometric and algebraic slice decomposition of the real quaternions
$\mathbb{H}$ underlying quaternionic slice analysis and the theory of the $S$-spectrum:

1. **Unit imaginary $2$-sphere (`Quaternion.imaginaryUnitSphere`)**:
   $\mathbb{S} = \{I \in \mathbb{H} \mid \mathrm{Re}(I) = 0 \text{ and } \|I\| = 1\}$, its
   algebraic characterization $I \in \mathbb{S} \iff I^2 = -1$, conjugation and inversion formulas,
   standard imaginary units, and compactness.
2. **Complex slice embeddings (`Quaternion.sliceEmbed`)**:
   For $I \in \mathbb{H}$, the $\mathbb{R}$-linear map $\iota_I(x + i y) = x + y I$ bundled as a
   continuous $\mathbb{R}$-linear map (`Quaternion.sliceEmbedCLM`), and for $I \in \mathbb{S}$ as
   an $\mathbb{R}$-linear isometry (`Quaternion.sliceLinearIsometry`) and unital $*$-algebra
   homomorphism (`Quaternion.sliceStarAlgHom`).
3. **Orthogonal slice frames, book decomposition, and unit-quaternion conjugacy**:
   Orthogonal frames $(1, I, J, I J)$ for $I, J \in \mathbb{S}$ with $\langle I, J \rangle = 0$,
   the splitting isomorphism $\mathbb{C} \times \mathbb{C} \simeq_L \mathbb{H}$
   (`Quaternion.sliceSplitCLE`), the open-book decomposition
   $\mathbb{H} = \bigcup_{I \in \mathbb{S}} \iota_I(\mathbb{C})$, and transitive conjugation by
   unit-norm quaternions.
4. **Axial $2$-spheres (`Quaternion.sAxialSphere`) and axial symmetry
   (`Quaternion.IsAxiallySymmetric`)**:
   $[p] = \{q \in \mathbb{H} \mid \mathrm{Re}(q) = \mathrm{Re}(p) \text{ and } \|q\| = \|p\|\}$,
   slice parameterizations, Ostrowski's unit-conjugacy characterization, compactness, and closure
   properties of axially symmetric sets.

## Main declarations

- `Quaternion.imaginaryUnitSphere`: the $2$-sphere $\mathbb{S} \subseteq \mathbb{H}$ of imaginary
  units.
- `Quaternion.sliceEmbed`, `Quaternion.sliceEmbedCLM`, `Quaternion.sliceLinearIsometry`,
  `Quaternion.sliceStarAlgHom`: complex slice embeddings $\mathbb{C} \to \mathbb{H}$.
- `Quaternion.sliceSplitCLE`: orthogonal splitting equivalence
  $(\mathbb{C} \times \mathbb{C}) \simeq_L[\mathbb{R}] \mathbb{H}$ along $I, J \in \mathbb{S}$.
- `Quaternion.sAxialSphere`: axial $2$-sphere $[p] \subseteq \mathbb{H}$ through $p$.
- `Quaternion.mem_sAxialSphere_iff_exists_norm_one_conj`: Ostrowski's theorem characterizing $[p]$
  as the conjugacy orbit of $p$ under unit-norm quaternions.
- `Quaternion.IsAxiallySymmetric`: axial symmetry predicate for subsets of $\mathbb{H}$.

## References

* Amedeo Altavilla, Samuele Mongodi, *Slice regular functions as covering maps and global
  $\star$-roots*, arXiv:2109.06920 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Unit imaginary $2$-sphere -/

section ImaginaryUnitSphere

/-- The $2$-sphere $\mathbb{S} = \{I \in \mathbb{H} \mid \mathrm{Re}(I) = 0 \wedge \|I\| = 1\}$ of
purely imaginary unit quaternions. -/
def imaginaryUnitSphere : Set ℍ :=
  {I : ℍ | I.re = 0 ∧ ‖I‖ = 1}

/-- Definitional unfolding of `Quaternion.imaginaryUnitSphere`. -/
theorem imaginaryUnitSphere_def : imaginaryUnitSphere = {I : ℍ | I.re = 0 ∧ ‖I‖ = 1} :=
  rfl

/-- Membership in $\mathbb{S}$: $I \in \mathbb{S}$ iff $\mathrm{Re}(I) = 0$ and $\|I\| = 1$. -/
@[simp, grind =]
theorem mem_imaginaryUnitSphere_iff {I : ℍ} :
    I ∈ imaginaryUnitSphere ↔ I.re = 0 ∧ ‖I‖ = 1 :=
  Iff.rfl

/-- A quaternion $I \in \mathbb{H}$ belongs to $\mathbb{S}$ if and only if $I^2 = -1$. -/
theorem mem_imaginaryUnitSphere_iff_sq_eq_neg_one {I : ℍ} :
    I ∈ imaginaryUnitSphere ↔ I ^ 2 = -1 := by
  constructor
  · rintro ⟨hre, hnorm⟩
    have hnsq : normSq I = 1 := by rw [normSq_eq_norm_mul_self, hnorm, mul_one]
    rw [sq_eq_neg_normSq.mpr hre, hnsq, coe_one]
  · intro hsq
    have hnorm2 : ‖I‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_neg, norm_one]
    have hnorm : ‖I‖ = 1 :=
      (sq_eq_one_iff.mp hnorm2).resolve_right fun hneg ↦ by linarith [norm_nonneg I]
    have hnsq : normSq I = 1 := by rw [normSq_eq_norm_mul_self, hnorm, mul_one]
    refine ⟨sq_eq_neg_normSq.mp ?_, hnorm⟩
    rw [hsq, hnsq, coe_one]

/-- A quaternion $I \in \mathbb{H}$ belongs to $\mathbb{S}$ if and only if $I \cdot I = -1$. -/
theorem mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one {I : ℍ} :
    I ∈ imaginaryUnitSphere ↔ I * I = -1 := by
  rw [mem_imaginaryUnitSphere_iff_sq_eq_neg_one, sq]

/-- Every $I \in \mathbb{S}$ has zero real part. -/
theorem re_eq_zero_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    I.re = 0 :=
  hI.1

/-- Every $I \in \mathbb{S}$ has unit norm. -/
theorem norm_eq_one_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    ‖I‖ = 1 :=
  hI.2

/-- Every $I \in \mathbb{S}$ coincides with its imaginary part. -/
theorem im_eq_self_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    I.im = I := by
  simpa [hI.1] using re_add_im I

/-- Every $I \in \mathbb{S}$ is nonzero. -/
theorem ne_zero_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    I ≠ 0 := by
  intro h0
  have : (0 : ℝ) = 1 := by simpa [h0] using hI.2
  exact zero_ne_one this

/-- Every $I \in \mathbb{S}$ satisfies $I^2 = -1$. -/
theorem sq_eq_neg_one_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    I ^ 2 = -1 :=
  mem_imaginaryUnitSphere_iff_sq_eq_neg_one.mp hI

/-- Every $I \in \mathbb{S}$ satisfies $I \cdot I = -1$. -/
theorem mul_self_eq_neg_one_of_mem_imaginaryUnitSphere {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) : I * I = -1 :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mp hI

/-- For $I \in \mathbb{S}$, quaternionic conjugation negates $I$: $\bar{I} = -I$. -/
theorem star_eq_neg_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    star I = -I :=
  star_eq_neg.mpr hI.1

/-- For $I \in \mathbb{S}$, the multiplicative inverse is $I^{-1} = -I$. -/
theorem inv_eq_neg_of_mem_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    I⁻¹ = -I := by
  rw [inv_def, normSq_eq_norm_mul_self, hI.2, mul_one, inv_one, one_smul,
    star_eq_neg_of_mem_imaginaryUnitSphere hI]

/-- Negation preserves membership in $\mathbb{S}$. -/
@[grind =]
theorem neg_mem_imaginaryUnitSphere_iff {I : ℍ} :
    -I ∈ imaginaryUnitSphere ↔ I ∈ imaginaryUnitSphere := by
  simp

/-- Quaternionic conjugation preserves membership in $\mathbb{S}$. -/
@[grind =]
theorem star_mem_imaginaryUnitSphere_iff {I : ℍ} :
    star I ∈ imaginaryUnitSphere ↔ I ∈ imaginaryUnitSphere := by
  simp

/-- The standard imaginary unit $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$ belongs to
$\mathbb{S}$. -/
theorem imI_mem_imaginaryUnitSphere : (⟨0, 1, 0, 0⟩ : ℍ) ∈ imaginaryUnitSphere :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mpr (by ext <;> simp)

/-- The standard imaginary unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$ belongs to
$\mathbb{S}$. -/
theorem imJ_mem_imaginaryUnitSphere : (⟨0, 0, 1, 0⟩ : ℍ) ∈ imaginaryUnitSphere :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mpr (by ext <;> simp)

/-- The standard imaginary unit $\mathbf{k} = \langle 0, 0, 0, 1 \rangle$ belongs to
$\mathbb{S}$. -/
theorem imK_mem_imaginaryUnitSphere : (⟨0, 0, 0, 1⟩ : ℍ) ∈ imaginaryUnitSphere :=
  mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one.mpr (by ext <;> simp)

/-- Zero does not belong to $\mathbb{S}$. -/
theorem zero_notMem_imaginaryUnitSphere : (0 : ℍ) ∉ imaginaryUnitSphere := by
  simp

/-- One does not belong to $\mathbb{S}$. -/
theorem one_notMem_imaginaryUnitSphere : (1 : ℍ) ∉ imaginaryUnitSphere := by
  simp

/-- The unit imaginary $2$-sphere $\mathbb{S}$ is nonempty. -/
theorem nonempty_imaginaryUnitSphere : imaginaryUnitSphere.Nonempty :=
  ⟨⟨0, 1, 0, 0⟩, imI_mem_imaginaryUnitSphere⟩

/-- The unit imaginary $2$-sphere $\mathbb{S}$ is closed in $\mathbb{H}$. -/
theorem isClosed_imaginaryUnitSphere : IsClosed imaginaryUnitSphere :=
  (isClosed_eq continuous_re continuous_const).inter
    (isClosed_eq continuous_norm continuous_const)

/-- The unit imaginary $2$-sphere $\mathbb{S}$ is compact in $\mathbb{H}$. -/
theorem isCompact_imaginaryUnitSphere : IsCompact imaginaryUnitSphere :=
  (isCompact_closedBall (0 : ℍ) 1).of_isClosed_subset isClosed_imaginaryUnitSphere
    fun I hI ↦ by simp [Metric.mem_closedBall, dist_zero_right, hI.2]

end ImaginaryUnitSphere

/-! ### 2. Complex slice embeddings -/

section SliceEmbed

/-- For a quaternion $I \in \mathbb{H}$, the real-linear slice map
$\iota_I : \mathbb{C} \to \mathbb{H}$ defined by $\iota_I(z) = \mathrm{Re}(z) + \mathrm{Im}(z) I$.
When $I \in \mathbb{S}$, $\iota_I$ is an isometric unital $*$-algebra embedding onto the complex
slice $\mathbb{C}_I = \mathbb{R} \oplus \mathbb{R} I$. -/
def sliceEmbed (I : ℍ) (z : ℂ) : ℍ :=
  (z.re : ℍ) + z.im • I

/-- Definitional unfolding of `Quaternion.sliceEmbed`. -/
theorem sliceEmbed_def (I : ℍ) (z : ℂ) : sliceEmbed I z = (z.re : ℍ) + z.im • I :=
  rfl

/-- For every $I \in \mathbb{H}$, $\iota_I(0) = 0$. -/
@[simp, grind =]
theorem sliceEmbed_zero (I : ℍ) : sliceEmbed I 0 = 0 := by
  simp [sliceEmbed_def]

/-- For every $I \in \mathbb{H}$, $\iota_I(1) = 1$. -/
@[simp, grind =]
theorem sliceEmbed_one (I : ℍ) : sliceEmbed I 1 = 1 := by
  simp [sliceEmbed_def]

/-- For every $I \in \mathbb{H}$ and $r \in \mathbb{R}$, $\iota_I(r) = r$. -/
@[simp, grind =]
theorem sliceEmbed_coe_real (I : ℍ) (r : ℝ) : sliceEmbed I r = r := by
  simp [sliceEmbed_def]

/-- For every $I \in \mathbb{H}$, $\iota_I(i) = I$. -/
@[simp, grind =]
theorem sliceEmbed_I (I : ℍ) : sliceEmbed I Complex.I = I := by
  simp [sliceEmbed_def]

/-- For every $I \in \mathbb{H}$, $\iota_I$ preserves addition. -/
theorem sliceEmbed_add (I : ℍ) (z w : ℂ) :
    sliceEmbed I (z + w) = sliceEmbed I z + sliceEmbed I w := by
  simp only [sliceEmbed_def, Complex.add_re, Complex.add_im, coe_add, add_smul]
  abel

/-- For every $I \in \mathbb{H}$, $\iota_I$ preserves subtraction. -/
theorem sliceEmbed_sub (I : ℍ) (z w : ℂ) :
    sliceEmbed I (z - w) = sliceEmbed I z - sliceEmbed I w := by
  simp only [sliceEmbed_def, Complex.sub_re, Complex.sub_im, coe_sub, sub_smul]
  abel

/-- For every $I \in \mathbb{H}$, $\iota_I$ commutes with negation. -/
theorem sliceEmbed_neg (I : ℍ) (z : ℂ) :
    sliceEmbed I (-z) = -sliceEmbed I z := by
  simp only [sliceEmbed_def, Complex.neg_re, Complex.neg_im, coe_neg, neg_smul, neg_add_rev]
  abel

/-- For every $I \in \mathbb{H}$, $\iota_I$ is $\mathbb{R}$-homogeneous. -/
theorem sliceEmbed_smul (I : ℍ) (r : ℝ) (z : ℂ) :
    sliceEmbed I (r • z) = r • sliceEmbed I z := by
  simp only [sliceEmbed_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, smul_add, smul_smul,
    ← coe_smul, smul_eq_mul]

/-- Along $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$, $\iota_{\mathbf{i}}$ coincides with the
canonical coercion $\mathbb{C} \hookrightarrow \mathbb{H}$. -/
@[simp, grind =]
theorem sliceEmbed_imI (z : ℂ) : sliceEmbed ⟨0, 1, 0, 0⟩ z = (z : ℍ) := by
  ext <;> simp [sliceEmbed_def, coeComplex]

/-- The slice map $\iota_I : \mathbb{C} \to \mathbb{H}$ bundled as a continuous $\mathbb{R}$-linear
map. -/
noncomputable def sliceEmbedCLM (I : ℍ) : ℂ →L[ℝ] ℍ :=
  Complex.reCLM.smulRight (1 : ℍ) + Complex.imCLM.smulRight I

/-- Evaluation of `Quaternion.sliceEmbedCLM I` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem sliceEmbedCLM_apply (I : ℍ) (z : ℂ) : sliceEmbedCLM I z = sliceEmbed I z := by
  simp [sliceEmbedCLM, sliceEmbed_def, Algebra.smul_def]

/-- For every $I \in \mathbb{H}$, the slice map $\iota_I : \mathbb{C} \to \mathbb{H}$ is
continuous. -/
@[continuity, fun_prop]
theorem continuous_sliceEmbed (I : ℍ) : Continuous (sliceEmbed I) := by
  have h : sliceEmbed I = ⇑(sliceEmbedCLM I) := funext fun z ↦ (sliceEmbedCLM_apply I z).symm
  rw [h]
  exact (sliceEmbedCLM I).continuous

/-- Negating the slice direction $I$ corresponds to precomposing $\iota_I$ with complex
conjugation. -/
theorem sliceEmbed_neg_left (I : ℍ) (z : ℂ) :
    sliceEmbed (-I) z = sliceEmbed I (star z) := by
  simp [sliceEmbed_def, smul_neg, neg_smul]

/-- For $I \in \mathbb{S}$, the real part of $\iota_I(z)$ equals $\mathrm{Re}(z)$. -/
theorem re_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    (sliceEmbed I z).re = z.re := by
  simp [sliceEmbed_def, hI.1]

/-- For $I \in \mathbb{S}$, the imaginary part of $\iota_I(z)$ equals $\mathrm{Im}(z) I$. -/
theorem im_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    (sliceEmbed I z).im = z.im • I := by
  simp [sliceEmbed_def, im_eq_self_of_mem_imaginaryUnitSphere hI]

/-- For $I \in \mathbb{S}$, the slice embedding $\iota_I : \mathbb{C} \to \mathbb{H}$ is
isometric. -/
theorem norm_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    ‖sliceEmbed I z‖ = ‖z‖ := by
  have hnsqI : normSq I = 1 := by rw [normSq_eq_norm_mul_self, hI.2, mul_one]
  have hcross : ((z.re : ℍ) * star (z.im • I)).re = 0 := by
    rw [star_smul, star_eq_neg_of_mem_imaginaryUnitSphere hI, coe_mul_eq_smul]
    simp [hI.1]
  have hsq : ‖sliceEmbed I z‖ ^ 2 = ‖z‖ ^ 2 := by
    calc ‖sliceEmbed I z‖ ^ 2
        = normSq ((z.re : ℍ) + z.im • I) := by rw [normSq_eq_norm_mul_self, sq, sliceEmbed_def]
      _ = z.re ^ 2 + z.im ^ 2 := by
          rw [normSq_add, normSq_coe, normSq_smul, hnsqI, mul_one, hcross, mul_zero, add_zero]
      _ = Complex.normSq z := by simp [Complex.normSq_apply, sq]
      _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  rw [← abs_of_nonneg (norm_nonneg (sliceEmbed I z)), ← Real.sqrt_sq_eq_abs, hsq,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg z)]

/-- For $I \in \mathbb{S}$, the slice embedding $\iota_I : \mathbb{C} \to \mathbb{H}$ is
injective. -/
theorem sliceEmbed_injective {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    Function.Injective (sliceEmbed I) := by
  intro z w hzw
  have hsub : sliceEmbed I (z - w) = 0 := by rw [sliceEmbed_sub, hzw, sub_self]
  have hnorm : ‖z - w‖ = 0 := by rw [← norm_sliceEmbed hI, hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- For $I \in \mathbb{S}$, the slice embedding $\iota_I$ is multiplicative. -/
theorem sliceEmbed_mul {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z w : ℂ) :
    sliceEmbed I (z * w) = sliceEmbed I z * sliceEmbed I w := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  simp only [sliceEmbed_def, ← coe_mul_eq_smul, add_mul, mul_add]
  have h1 : (z.re : ℍ) * (w.re : ℍ) = ↑(z.re * w.re) := (coe_mul z.re w.re).symm
  have h2 : (z.re : ℍ) * ((w.im : ℍ) * I) = ↑(z.re * w.im) * I := by
    rw [← mul_assoc, coe_mul]
  have h3 : (z.im : ℍ) * I * (w.re : ℍ) = ↑(z.im * w.re) * I := by
    rw [mul_assoc, ← coe_commutes w.re I, ← mul_assoc, coe_mul]
  have h4 : (z.im : ℍ) * I * ((w.im : ℍ) * I) = -↑(z.im * w.im) := by
    calc (z.im : ℍ) * I * ((w.im : ℍ) * I)
        = (z.im : ℍ) * (I * (w.im : ℍ)) * I := by simp [mul_assoc]
      _ = (z.im : ℍ) * ((w.im : ℍ) * I) * I := by rw [coe_commutes w.im I]
      _ = ↑(z.im * w.im) * (I * I) := by rw [← mul_assoc, coe_mul, mul_assoc]
      _ = -↑(z.im * w.im) := by rw [hII, mul_neg_one]
  rw [h1, h2, h3, h4, Complex.mul_re, Complex.mul_im, coe_sub, coe_add, add_mul]
  abel

/-- For $I \in \mathbb{S}$, the slice embedding $\iota_I$ preserves natural-number powers. -/
theorem sliceEmbed_pow {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) (n : ℕ) :
    sliceEmbed I (z ^ n) = sliceEmbed I z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, sliceEmbed_mul hI, ih]

/-- For $I \in \mathbb{S}$, the slice embedding $\iota_I$ intertwines complex and quaternionic
conjugation. -/
theorem star_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    star (sliceEmbed I z) = sliceEmbed I (star z) := by
  simp [sliceEmbed_def, star_eq_neg_of_mem_imaginaryUnitSphere hI, smul_neg, neg_smul]

/-- For $I \in \mathbb{S}$, replacing $I$ by $\bar{I}$ precomposes $\iota_I$ with complex
conjugation. -/
theorem sliceEmbed_star_left {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceEmbed (star I) z = sliceEmbed I (star z) := by
  rw [star_eq_neg_of_mem_imaginaryUnitSphere hI, sliceEmbed_neg_left]

/-- For $I \in \mathbb{S}$, $\iota_I : \mathbb{C} \to \mathbb{H}$ bundled as an $\mathbb{R}$-linear
isometry. -/
noncomputable def sliceLinearIsometry {I : ℍ} (hI : I ∈ imaginaryUnitSphere) : ℂ →ₗᵢ[ℝ] ℍ where
  toLinearMap := (sliceEmbedCLM I).toLinearMap
  norm_map' z := by simpa using norm_sliceEmbed hI z

/-- Evaluation of `Quaternion.sliceLinearIsometry hI` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem sliceLinearIsometry_apply {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceLinearIsometry hI z = sliceEmbed I z :=
  sliceEmbedCLM_apply I z

/-- For $I \in \mathbb{S}$, $\iota_I : \mathbb{C} \to \mathbb{H}$ bundled as a unital
$\mathbb{R}$-$*$-algebra homomorphism. -/
noncomputable def sliceStarAlgHom {I : ℍ} (hI : I ∈ imaginaryUnitSphere) : ℂ →⋆ₐ[ℝ] ℍ where
  toFun := sliceEmbed I
  map_one' := sliceEmbed_one I
  map_mul' := sliceEmbed_mul hI
  map_zero' := sliceEmbed_zero I
  map_add' := sliceEmbed_add I
  commutes' r := sliceEmbed_coe_real I r
  map_star' z := (star_sliceEmbed hI z).symm

/-- Evaluation of `Quaternion.sliceStarAlgHom hI` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem sliceStarAlgHom_apply {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceStarAlgHom hI z = sliceEmbed I z :=
  rfl

/-- For $I \in \mathbb{S}$ and every $z \in \mathbb{C}$, $\iota_I(z^{-1}) = \iota_I(z)^{-1}$. -/
theorem sliceEmbed_inv {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceEmbed I z⁻¹ = (sliceEmbed I z)⁻¹ :=
  map_inv₀ (sliceStarAlgHom hI).toAlgHom.toRingHom z

end SliceEmbed

/-! ### 3. Orthogonal slice frames, book decomposition, and unit-quaternion conjugacy -/

section OrthogonalFramesAndBook

/-- If $I, J \in \mathbb{S}$ are orthogonal in $\mathbb{H}$, then their product $I J$ also belongs
to $\mathbb{S}$. -/
theorem mul_mem_imaginaryUnitSphere_of_inner_eq_zero {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) :
    I * J ∈ imaginaryUnitSphere := by
  refine ⟨?_, by rw [norm_mul, hI.2, hJ.2, mul_one]⟩
  have hstar : ⟪I, J⟫ = -(I * J).re := by
    rw [inner_def, star_eq_neg_of_mem_imaginaryUnitSphere hJ, mul_neg, re_neg]
  linarith

/-- Orthogonal imaginary units $I, J \in \mathbb{S}$ anticommute: $I J = -J I$. -/
theorem anticommute_of_mem_imaginaryUnitSphere_of_inner_eq_zero {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) :
    I * J = -(J * I) := by
  have hprod := mul_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ
  have hstar : star (I * J) = J * I := by
    rw [star_mul, star_eq_neg_of_mem_imaginaryUnitSphere hJ,
      star_eq_neg_of_mem_imaginaryUnitSphere hI, neg_mul_neg]
  have hneg : J * I = -(I * J) := by rw [← hstar, star_eq_neg_of_mem_imaginaryUnitSphere hprod]
  rw [hneg, neg_neg]

/-- If $I, J \in \mathbb{S}$ satisfy $\langle I, J \rangle = 0$, then $J$ intertwines $\iota_I(z)$
with $\iota_I(\bar{z})$: $\iota_I(z) J = J \iota_I(\bar{z})$. -/
theorem sliceEmbed_mul_symm_of_inner_eq_zero {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    sliceEmbed I z * J = J * sliceEmbed I (star z) := by
  have hanti := anticommute_of_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ
  simp only [sliceEmbed_def, Complex.star_def, Complex.conj_re, Complex.conj_im, add_mul, mul_add,
    ← coe_mul_eq_smul, coe_neg, neg_mul, mul_neg]
  rw [coe_commutes z.re J, mul_assoc (z.im : ℍ) I J, hanti, mul_neg,
    ← mul_assoc J (z.im : ℍ) I, ← coe_commutes z.im J, mul_assoc (z.im : ℍ) J I]

/-- If $I, J \in \mathbb{S}$ satisfy $\langle I, J \rangle = 0$, the subspaces $\iota_I(\mathbb{C})$
and $\iota_I(\mathbb{C}) J$ are orthogonal in $\mathbb{H}$. -/
theorem inner_sliceEmbed_mul_eq_zero {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    (z w : ℂ) : ⟪sliceEmbed I z, sliceEmbed I w * J⟫ = 0 := by
  rw [inner_def, star_mul, star_eq_neg_of_mem_imaginaryUnitSphere hJ,
    star_sliceEmbed hI, neg_mul, mul_neg, ← mul_assoc,
    sliceEmbed_mul_symm_of_inner_eq_zero hI hJ hIJ z, mul_assoc,
    ← sliceEmbed_mul hI]
  set u : ℂ := star z * star w
  have hprod := mul_mem_imaginaryUnitSphere_of_inner_eq_zero hJ hI (by rw [real_inner_comm, hIJ])
  simp only [sliceEmbed_def, mul_add, mul_smul_comm, neg_add_rev, re_add, re_neg,
    mul_coe_eq_smul, re_smul, smul_eq_mul, hJ.1, hprod.1, mul_zero, neg_zero, add_zero]

/-- Pythagorean norm identity for the orthogonal splitting $\iota_I(z) + \iota_I(w) J$ along
orthogonal imaginary units $I, J \in \mathbb{S}$. -/
theorem norm_sq_sliceEmbed_add_mul {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    (z w : ℂ) : ‖sliceEmbed I z + sliceEmbed I w * J‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have horth := inner_sliceEmbed_mul_eq_zero hI hJ hIJ z w
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_mul, hJ.2, mul_one,
    norm_sliceEmbed hI, norm_sliceEmbed hI]

private lemma expand_orthonormal_frame_coord {a₁ a₂ a₃ b₁ b₂ b₃ x₁ x₂ x₃ : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 1)
    (hab : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ = 0) :
    (a₁ * x₁ + a₂ * x₂ + a₃ * x₃) * a₁ + (b₁ * x₁ + b₂ * x₂ + b₃ * x₃) * b₁ +
      ((a₂ * b₃ - a₃ * b₂) * x₁ + (a₃ * b₁ - a₁ * b₃) * x₂ +
        (a₁ * b₂ - a₂ * b₁) * x₃) * (a₂ * b₃ - a₃ * b₂) = x₁ := by
  linear_combination
    ((b₂ ^ 2 + b₃ ^ 2) * x₁ - b₁ * b₂ * x₂ - b₁ * b₃ * x₃) * ha +
      ((1 - a₁ ^ 2) * x₁ - a₁ * a₂ * x₂ - a₁ * a₃ * x₃) * hb +
      ((2 * a₁ * b₁ - (a₁ * b₁ + a₂ * b₂ + a₃ * b₃)) * x₁ +
        (a₁ * b₂ + a₂ * b₁) * x₂ + (a₁ * b₃ + a₃ * b₁) * x₃) * hab

private lemma inner_eq_im_dot_of_re_eq_zero (q : ℍ) {v : ℍ} (hv : v.re = 0) :
    ⟪q, v⟫ = v.imI * q.imI + v.imJ * q.imJ + v.imK * q.imK := by
  rw [inner_def, star_eq_neg.mpr hv]
  simp only [mul_neg, re_neg, re_mul, hv]
  ring

private lemma im_sq_sum_eq_one_of_mem_imaginaryUnitSphere {v : ℍ}
    (hv : v ∈ imaginaryUnitSphere) : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
  have hnsq : normSq v = 1 := by rw [normSq_eq_norm_mul_self, hv.2, mul_one]
  rw [normSq_def'] at hnsq
  change v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 at hnsq
  linarith [show v.re ^ 2 = 0 by simp [hv.1]]

/-- For orthogonal imaginary units $I, J \in \mathbb{S}$, the Gentili--Struppa orthogonal splitting
$(\mathbb{C} \times \mathbb{C}) \simeq_L[\mathbb{R}] \mathbb{H}$ sending
$(z, w) \mapsto \iota_I(z) + \iota_I(w) J$, with explicit coordinate inverse
$q \mapsto (\mathrm{Re}(q) + i \langle q, I \rangle,\,
\langle q, J \rangle + i \langle q, I J \rangle)$. -/
noncomputable def sliceSplitCLE {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) :
    (ℂ × ℂ) ≃L[ℝ] ℍ where
  toFun p := sliceEmbed I p.1 + sliceEmbed I p.2 * J
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, sliceEmbed_add, add_mul]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, sliceEmbed_smul, smul_mul_assoc, RingHom.id_apply,
      smul_add]
  invFun q := (⟨q.re, ⟪q, I⟫⟩, ⟨⟪q, J⟫, ⟪q, I * J⟫⟩)
  left_inv := by
    rintro ⟨z, w⟩
    have hprod := mul_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ
    have h1I : ⟪(z.re : ℍ), I⟫ = 0 := by
      rw [inner_def, star_eq_neg_of_mem_imaginaryUnitSphere hI, mul_neg, re_neg, coe_mul_eq_smul,
        re_smul, hI.1, smul_zero, neg_zero]
    have h1J : ⟪(z.re : ℍ), J⟫ = 0 := by
      rw [inner_def, star_eq_neg_of_mem_imaginaryUnitSphere hJ, mul_neg, re_neg, coe_mul_eq_smul,
        re_smul, hJ.1, smul_zero, neg_zero]
    have h1IJ : ⟪(z.re : ℍ), I * J⟫ = 0 := by
      rw [inner_def, star_eq_neg_of_mem_imaginaryUnitSphere hprod, mul_neg, re_neg, coe_mul_eq_smul,
        re_smul, hprod.1, smul_zero, neg_zero]
    have hJI : ⟪J, I⟫ = 0 := by rw [real_inner_comm, hIJ]
    have hI_IJ : ⟪I, I * J⟫ = 0 := by
      simpa using inner_sliceEmbed_mul_eq_zero hI hJ hIJ Complex.I Complex.I
    have hIJ_I : ⟪I * J, I⟫ = 0 := by rw [real_inner_comm, hI_IJ]
    have hJ_IJ : ⟪J, I * J⟫ = 0 := by
      rw [inner_def, star_eq_neg_of_mem_imaginaryUnitSphere hprod, mul_neg,
        anticommute_of_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ, mul_neg, neg_neg,
        ← mul_assoc, mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hJ, neg_one_mul, re_neg, hI.1,
        neg_zero]
    have hIJ_J : ⟪I * J, J⟫ = 0 := by rw [real_inner_comm, hJ_IJ]
    have hexp : sliceEmbed I z + sliceEmbed I w * J =
        (z.re : ℍ) + z.im • I + (w.re • J + w.im • (I * J)) := by
      simp only [sliceEmbed_def, add_mul, coe_mul_eq_smul, smul_mul_assoc]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
    · simp only [hexp, re_add, re_coe, re_smul, hI.1, hJ.1, hprod.1, smul_zero, add_zero]
    · simp only [hexp, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hI.2, one_pow, mul_one, h1I, hJI, hIJ_I, mul_zero, add_zero,
        zero_add]
    · simp only [hexp, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hJ.2, one_pow, mul_one, h1J, hIJ, hIJ_J, mul_zero, add_zero,
        zero_add]
    · simp only [hexp, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hprod.2, one_pow, mul_one, h1IJ, hI_IJ, hJ_IJ, mul_zero,
        add_zero, zero_add]
  right_inv q := by
    have ha := im_sq_sum_eq_one_of_mem_imaginaryUnitSphere hI
    have hb := im_sq_sum_eq_one_of_mem_imaginaryUnitSphere hJ
    have hab : I.imI * J.imI + I.imJ * J.imJ + I.imK * J.imK = 0 := by
      linarith [hIJ, inner_eq_im_dot_of_re_eq_zero I hJ.1]
    have hprod := mul_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ
    have hIJ_re : (I * J).re = 0 := hprod.1
    have hIJ_I : (I * J).imI = I.imJ * J.imK - I.imK * J.imJ := by simp [hI.1, hJ.1]
    have hIJ_J : (I * J).imJ = I.imK * J.imI - I.imI * J.imK := by
      simp only [imJ_mul, hI.1, hJ.1]
      ring
    have hIJ_K : (I * J).imK = I.imI * J.imJ - I.imJ * J.imI := by
      simp only [imK_mul, hI.1, hJ.1]
      ring
    dsimp only
    rw [inner_eq_im_dot_of_re_eq_zero q hI.1, inner_eq_im_dot_of_re_eq_zero q hJ.1,
      inner_eq_im_dot_of_re_eq_zero q hprod.1, hIJ_I, hIJ_J, hIJ_K]
    have hexp (z w : ℂ) :
        sliceEmbed I z + sliceEmbed I w * J =
          (z.re : ℍ) + z.im • I + (w.re • J + w.im • (I * J)) := by
      simp only [sliceEmbed_def, add_mul, coe_mul_eq_smul, smul_mul_assoc]
    rw [hexp]
    ext
    · simp only [re_add, re_coe, re_smul, hI.1, hJ.1, hIJ_re, smul_zero, add_zero]
    · simp only [imI_add, imI_coe, imI_smul, smul_eq_mul, hIJ_I, zero_add, ← add_assoc]
      exact expand_orthonormal_frame_coord ha hb hab
    · simp only [imJ_add, imJ_coe, imJ_smul, smul_eq_mul, hIJ_J, zero_add, ← add_assoc]
      have h := expand_orthonormal_frame_coord
        (x₁ := q.imJ) (x₂ := q.imK) (x₃ := q.imI)
        (by linarith [ha] : I.imJ ^ 2 + I.imK ^ 2 + I.imI ^ 2 = 1)
        (by linarith [hb] : J.imJ ^ 2 + J.imK ^ 2 + J.imI ^ 2 = 1)
        (by linarith [hab] : I.imJ * J.imJ + I.imK * J.imK + I.imI * J.imI = 0)
      linarith [h]
    · simp only [imK_add, imK_coe, imK_smul, smul_eq_mul, hIJ_K, zero_add, ← add_assoc]
      have h := expand_orthonormal_frame_coord
        (x₁ := q.imK) (x₂ := q.imI) (x₃ := q.imJ)
        (by linarith [ha] : I.imK ^ 2 + I.imI ^ 2 + I.imJ ^ 2 = 1)
        (by linarith [hb] : J.imK ^ 2 + J.imI ^ 2 + J.imJ ^ 2 = 1)
        (by linarith [hab] : I.imK * J.imK + I.imI * J.imI + I.imJ * J.imJ = 0)
      linarith [h]
  continuous_toFun :=
    ((continuous_sliceEmbed I).comp continuous_fst).add
      (((continuous_sliceEmbed I).comp continuous_snd).mul continuous_const)
  continuous_invFun := by
    have hmk : ∀ f g : ℍ → ℝ, Continuous f → Continuous g →
        Continuous (fun q : ℍ ↦ (⟨f q, g q⟩ : ℂ)) := fun f g hf hg ↦ by
      have heq : (fun q : ℍ ↦ (⟨f q, g q⟩ : ℂ)) =
          fun q ↦ (f q : ℂ) + (g q : ℂ) * Complex.I := by
        ext q : 1
        exact Complex.ext (by simp) (by simp)
      rw [heq]
      exact (Complex.continuous_ofReal.comp hf).add
        ((Complex.continuous_ofReal.comp hg).mul continuous_const)
    exact (hmk _ _ continuous_re (continuous_id.inner continuous_const)).prodMk
      (hmk _ _ (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))

/-- Forward evaluation of `Quaternion.sliceSplitCLE hI hJ hIJ`. -/
@[simp, grind =]
theorem sliceSplitCLE_apply {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    (p : ℂ × ℂ) :
    sliceSplitCLE hI hJ hIJ p = sliceEmbed I p.1 + sliceEmbed I p.2 * J :=
  rfl

/-- Inverse coordinate evaluation of `(Quaternion.sliceSplitCLE hI hJ hIJ).symm`. -/
@[simp, grind =]
theorem sliceSplitCLE_symm_apply {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (q : ℍ) :
    (sliceSplitCLE hI hJ hIJ).symm q = (⟨q.re, ⟪q, I⟫⟩, ⟨⟪q, J⟫, ⟪q, I * J⟫⟩) :=
  rfl

/-- Euclidean norm of `sliceSplitCLE hI hJ hIJ p` in terms of its two complex slice coordinates. -/
theorem norm_sliceSplitCLE {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    (p : ℂ × ℂ) :
    ‖sliceSplitCLE hI hJ hIJ p‖ = Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  rw [← abs_of_nonneg (norm_nonneg _), ← Real.sqrt_sq_eq_abs, sliceSplitCLE_apply,
    norm_sq_sliceEmbed_add_mul hI hJ hIJ]

/-- Uniqueness of complex coordinates in the Gentili--Struppa orthogonal slice splitting. -/
theorem sliceEmbed_add_mul_eq_iff {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z₁ w₁ z₂ w₂ : ℂ} :
    sliceEmbed I z₁ + sliceEmbed I w₁ * J = sliceEmbed I z₂ + sliceEmbed I w₂ * J ↔
      z₁ = z₂ ∧ w₁ = w₂ := by
  simpa [Prod.ext_iff] using (sliceSplitCLE hI hJ hIJ).injective.eq_iff (a := (z₁, w₁))
    (b := (z₂, w₂))

/-- Every quaternion $q \in \mathbb{H}$ admits a unique pair $(z, w) \in \mathbb{C} \times
\mathbb{C}$ such that $\iota_I(z) + \iota_I(w) J = q$. -/
theorem existsUnique_sliceEmbed_add_mul {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (q : ℍ) :
    ∃! p : ℂ × ℂ, sliceEmbed I p.1 + sliceEmbed I p.2 * J = q := by
  simpa using (sliceSplitCLE hI hJ hIJ).bijective.existsUnique q

/-- Every quaternion $I \in \mathbb{H}$ admits an imaginary unit
$J \in \mathbb{S}$ orthogonal to $I$, i.e. satisfying $\langle I, J \rangle = 0$. -/
theorem exists_mem_imaginaryUnitSphere_orthogonal (I : ℍ) :
    ∃ J ∈ imaginaryUnitSphere, ⟪I, J⟫ = 0 := by
  by_cases hIJ0 : I.imI = 0 ∧ I.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, imI_mem_imaginaryUnitSphere, ?_⟩
    rw [inner_eq_im_dot_of_re_eq_zero I rfl]
    simp [hIJ0.1]
  · set v : ℍ := ⟨0, -I.imJ, I.imI, 0⟩
    have hv0 : v ≠ 0 := by
      intro h0
      apply hIJ0
      exact ⟨by simpa [v] using congrArg QuaternionAlgebra.imJ h0,
        by simpa [v] using congrArg QuaternionAlgebra.imI h0⟩
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨‖v‖⁻¹ • v, ⟨by simp [v], ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    · rw [inner_smul_right, inner_eq_im_dot_of_re_eq_zero I (by rfl : v.re = 0)]
      simp only [v]
      ring

/-- Every quaternion $q \in \mathbb{H}$ lies in at least one slice $\iota_I(\mathbb{C})$ with
$I \in \mathbb{S}$, realized explicitly at $\mathrm{Re}(q) + i \|\mathrm{Im}(q)\|$. -/
theorem exists_mem_imaginaryUnitSphere_sliceEmbed (q : ℍ) :
    ∃ I ∈ imaginaryUnitSphere, sliceEmbed I ⟨q.re, ‖q.im‖⟩ = q := by
  by_cases him : q.im = 0
  · refine ⟨⟨0, 1, 0, 0⟩, imI_mem_imaginaryUnitSphere, ?_⟩
    simpa [sliceEmbed_def, him] using re_add_im q
  · have hpos : 0 < ‖q.im‖ := norm_pos_iff.mpr him
    refine ⟨‖q.im‖⁻¹ • q.im, ⟨by simp, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · simp only [sliceEmbed_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, re_add_im]

/-- Open-book decomposition of $\mathbb{H}$: the union of all complex slices $\iota_I(\mathbb{C})$
over $I \in \mathbb{S}$ covers $\mathbb{H}$. -/
theorem iUnion_range_sliceEmbed :
    (⋃ I ∈ imaginaryUnitSphere, Set.range (sliceEmbed I)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun q ↦ Set.mem_iUnion₂.mpr ?_
  obtain ⟨I, hI, hq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  exact ⟨I, hI, ⟨⟨q.re, ‖q.im‖⟩, hq⟩⟩

/-- Two distinct non-antipodal slices $\iota_I(\mathbb{C})$ and $\iota_J(\mathbb{C})$
($I, J \in \mathbb{S}$, $J \ne \pm I$) intersect strictly along the real axis $\mathbb{R} \subseteq
\mathbb{H}$. -/
theorem range_sliceEmbed_inter_eq_range_coe_real {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hne : J ≠ I) (hneg : J ≠ -I) :
    Set.range (sliceEmbed I) ∩ Set.range (sliceEmbed J) = Set.range ((↑) : ℝ → ℍ) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro q ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    have hre : w.re = z.re := by
      have := congrArg QuaternionAlgebra.re hw
      rwa [re_sliceEmbed hJ, re_sliceEmbed hI] at this
    have him : w.im • J = z.im • I := by
      have := hw
      simp only [sliceEmbed_def, hre] at this
      exact add_left_cancel this
    have habs : |w.im| = |z.im| := by
      have := congrArg norm him
      simpa [norm_smul, Real.norm_eq_abs, hI.2, hJ.2] using this
    have hwim : w.im = 0 := by
      by_contra h0
      rcases abs_eq_abs.mp habs with heq | heq
      · apply hne
        calc J = (w.im⁻¹ * w.im) • J := by rw [inv_mul_cancel₀ h0, one_smul]
          _ = w.im⁻¹ • (z.im • I) := by rw [mul_smul, him]
          _ = I := by rw [← heq, smul_smul, inv_mul_cancel₀ h0, one_smul]
      · apply hneg
        have hzim : z.im = -w.im := by linarith
        calc J = (w.im⁻¹ * w.im) • J := by rw [inv_mul_cancel₀ h0, one_smul]
          _ = w.im⁻¹ • (z.im • I) := by rw [mul_smul, him]
          _ = -I := by rw [hzim, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
    exact ⟨w.re, by simp [← hw, sliceEmbed_def, hwim]⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨⟨r, sliceEmbed_coe_real I r⟩, ⟨r, sliceEmbed_coe_real J r⟩⟩

/-- Any two imaginary units $I, J \in \mathbb{S}$ are conjugate by a unit-norm quaternion
$u \in \mathbb{H}$ with $\|u\| = 1$. -/
theorem exists_norm_one_conj_imaginaryUnitSphere {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) :
    ∃ u : ℍ, ‖u‖ = 1 ∧ u * I * u⁻¹ = J := by
  obtain ⟨w, hw⟩ := TauCeti.Quaternion.exists_unit_conj_of_mul_self_eq_neg_one
    (mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI)
    (mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hJ)
  set w₀ : ℍ := (w : ℍ)
  have hw0 : w₀ ≠ 0 := w.ne_zero
  have hwpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']
  · have hinv : (‖w₀‖⁻¹ • w₀)⁻¹ = ‖w₀‖ • w₀⁻¹ := by
      rw [← coe_mul_eq_smul, mul_inv_rev, ← coe_inv, inv_inv, ← coe_commutes, coe_mul_eq_smul]
    rw [hinv, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hwpos.ne', one_smul, ← Units.val_inv_eq_inv_val w, ← hw]

/-- If conjugation by a nonzero quaternion $u$ sends $I$ to $J$, then it intertwines $\iota_I$ and
$\iota_J$ on all of $\mathbb{C}$. -/
theorem conj_sliceEmbed_of_conj_eq {I J u : ℍ}
    (hu : u ≠ 0) (hconj : u * I * u⁻¹ = J) (z : ℂ) :
    u * sliceEmbed I z * u⁻¹ = sliceEmbed J z := by
  simp only [sliceEmbed_def, mul_add, add_mul, ← coe_mul_eq_smul]
  have h1 : u * (z.re : ℍ) * u⁻¹ = (z.re : ℍ) := by
    rw [← coe_commutes z.re u, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have h2 : u * ((z.im : ℍ) * I) * u⁻¹ = (z.im : ℍ) * J := by
    calc u * ((z.im : ℍ) * I) * u⁻¹
        = (u * (z.im : ℍ)) * I * u⁻¹ := by rw [← mul_assoc u (z.im : ℍ) I]
      _ = (z.im : ℍ) * (u * I * u⁻¹) := by rw [← coe_commutes z.im u]; simp [mul_assoc]
      _ = (z.im : ℍ) * J := by rw [hconj]
  rw [h1, h2]

end OrthogonalFramesAndBook

/-! ### 4. Axial $2$-spheres and axial symmetry -/

section AxialSpheres

/-- The axial $2$-sphere $[p] \subseteq \mathbb{H}$ generated by $p \in \mathbb{H}$, consisting of
all quaternions $q \in \mathbb{H}$ with the same real part and norm as $p$. -/
def sAxialSphere (p : ℍ) : Set ℍ :=
  {q : ℍ | q.re = p.re ∧ ‖q‖ = ‖p‖}

/-- Definitional unfolding of `Quaternion.sAxialSphere`. -/
theorem sAxialSphere_def (p : ℍ) : sAxialSphere p = {q : ℍ | q.re = p.re ∧ ‖q‖ = ‖p‖} :=
  rfl

/-- Membership in $[p]$: $q \in [p]$ iff $\mathrm{Re}(q) = \mathrm{Re}(p)$ and $\|q\| = \|p\|$. -/
@[simp, grind =]
theorem mem_sAxialSphere_iff {p q : ℍ} :
    q ∈ sAxialSphere p ↔ q.re = p.re ∧ ‖q‖ = ‖p‖ :=
  Iff.rfl

/-- Every quaternion belongs to its own axial $2$-sphere. -/
theorem self_mem_sAxialSphere (p : ℍ) : p ∈ sAxialSphere p :=
  ⟨rfl, rfl⟩

/-- Every quaternion's conjugate belongs to its axial $2$-sphere. -/
theorem star_mem_sAxialSphere (p : ℍ) : star p ∈ sAxialSphere p :=
  ⟨re_star p, norm_star p⟩

/-- Symmetry of the axial co-sphericity relation $q \in [p] \iff p \in [q]$. -/
theorem mem_sAxialSphere_comm {p q : ℍ} : q ∈ sAxialSphere p ↔ p ∈ sAxialSphere q := by
  simp [eq_comm]

/-- If $q \in [p]$, then $[q] = [p]$. -/
theorem sAxialSphere_eq_of_mem {p q : ℍ} (h : q ∈ sAxialSphere p) :
    sAxialSphere q = sAxialSphere p := by
  ext r
  simp [h.1, h.2]

/-- Conjugation preserves the generated axial $2$-sphere: $[\bar{p}] = [p]$. -/
@[simp, grind =]
theorem sAxialSphere_star (p : ℍ) : sAxialSphere (star p) = sAxialSphere p :=
  sAxialSphere_eq_of_mem (star_mem_sAxialSphere p)

/-- The axial $2$-sphere through $0$ is the singleton $\{0\}$. -/
@[simp, grind =]
theorem sAxialSphere_zero : sAxialSphere 0 = {0} := by
  ext q
  simp only [mem_sAxialSphere_iff, re_zero, norm_zero, norm_eq_zero, Set.mem_singleton_iff,
    and_iff_right_iff_imp]
  rintro rfl
  exact re_zero

private lemma norm_sq_eq_re_sq_add_norm_im_sq (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := by
  have hcross : ((q.re : ℍ) * star q.im).re = 0 := by simp [coe_mul_eq_smul]
  calc ‖q‖ ^ 2 = normSq ((q.re : ℍ) + q.im) := by rw [re_add_im, normSq_eq_norm_mul_self, sq]
    _ = q.re ^ 2 + ‖q.im‖ ^ 2 := by
        rw [normSq_add, normSq_coe, normSq_eq_norm_mul_self, sq (‖q.im‖), hcross, mul_zero,
          add_zero]

/-- For every real scalar $r \in \mathbb{R}$, the axial $2$-sphere $[r]$ is $\{r\}$. -/
@[simp, grind =]
theorem sAxialSphere_coe_real (r : ℝ) : sAxialSphere (r : ℍ) = {(r : ℍ)} := by
  ext q
  constructor
  · rintro ⟨hre, hnorm⟩
    have hsq : ‖q.im‖ ^ 2 = 0 := by
      have h1 := norm_sq_eq_re_sq_add_norm_im_sq q
      have h2 := norm_sq_eq_re_sq_add_norm_im_sq (r : ℍ)
      simp only [im_coe, norm_zero, sq (0 : ℝ), mul_zero, add_zero] at h2
      linarith [show ‖q‖ ^ 2 = ‖(r : ℍ)‖ ^ 2 by rw [hnorm],
        show q.re ^ 2 = (r : ℍ).re ^ 2 by rw [hre]]
    have him : q.im = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    simpa [hre, him] using (re_add_im q).symm
  · rintro rfl
    exact self_mem_sAxialSphere (r : ℍ)

/-- For $I \in \mathbb{S}$, the axial $2$-sphere $[I]$ coincides with $\mathbb{S}$. -/
theorem sAxialSphere_eq_imaginaryUnitSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) :
    sAxialSphere I = imaginaryUnitSphere := by
  ext q
  simp [hI.1, hI.2]

/-- The axial $2$-sphere through $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$ is $\mathbb{S}$. -/
theorem sAxialSphere_imI_eq_imaginaryUnitSphere :
    sAxialSphere ⟨0, 1, 0, 0⟩ = imaginaryUnitSphere :=
  sAxialSphere_eq_imaginaryUnitSphere imI_mem_imaginaryUnitSphere

/-- Characterization of $[p]$ by equality of real parts and norms of imaginary parts. -/
theorem mem_sAxialSphere_iff_re_eq_and_norm_im_eq {p q : ℍ} :
    q ∈ sAxialSphere p ↔ q.re = p.re ∧ ‖q.im‖ = ‖p.im‖ := by
  refine ⟨fun ⟨hre, hnorm⟩ ↦ ⟨hre, ?_⟩, fun ⟨hre, him⟩ ↦ ⟨hre, ?_⟩⟩
  · have hsq : ‖q.im‖ ^ 2 = ‖p.im‖ ^ 2 := by
      linarith [norm_sq_eq_re_sq_add_norm_im_sq q, norm_sq_eq_re_sq_add_norm_im_sq p,
        show ‖q‖ ^ 2 = ‖p‖ ^ 2 by rw [hnorm], show q.re ^ 2 = p.re ^ 2 by rw [hre]]
    rw [← abs_of_nonneg (norm_nonneg q.im), ← Real.sqrt_sq_eq_abs, hsq,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg p.im)]
  · have hsq : ‖q‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq_re_sq_add_norm_im_sq q, norm_sq_eq_re_sq_add_norm_im_sq p, hre, him]
    rw [← abs_of_nonneg (norm_nonneg q), ← Real.sqrt_sq_eq_abs, hsq,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg p)]

/-- For any $I \in \mathbb{S}$ and $p \in \mathbb{H}$,
$\iota_I(\mathrm{Re}(p) + i \|\mathrm{Im}(p)\|)$ belongs to $[p]$. -/
theorem sliceEmbed_re_norm_im_mem_sAxialSphere {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (p : ℍ) :
    sliceEmbed I ⟨p.re, ‖p.im‖⟩ ∈ sAxialSphere p := by
  rw [mem_sAxialSphere_iff_re_eq_and_norm_im_eq, re_sliceEmbed hI, im_sliceEmbed hI]
  simp [norm_smul, hI.2]

/-- Slice parameterization of $[p]$: $q \in [p]$ if and only if $q =
\iota_I(\mathrm{Re}(p) + i \|\mathrm{Im}(p)\|)$ for some $I \in \mathbb{S}$. -/
theorem mem_sAxialSphere_iff_exists_imaginaryUnitSphere {p q : ℍ} :
    q ∈ sAxialSphere p ↔ ∃ I ∈ imaginaryUnitSphere, sliceEmbed I ⟨p.re, ‖p.im‖⟩ = q := by
  constructor
  · intro hq
    obtain ⟨hre, him⟩ := mem_sAxialSphere_iff_re_eq_and_norm_im_eq.mp hq
    obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
    exact ⟨I, hI, by simpa [hre, him] using hIq⟩
  · rintro ⟨I, hI, rfl⟩
    exact sliceEmbed_re_norm_im_mem_sAxialSphere hI p

/-- For $I, J \in \mathbb{S}$ and $z \in \mathbb{C}$, $\iota_J(z) \in [\iota_I(z)]$. -/
theorem sliceEmbed_mem_sAxialSphere_sliceEmbed {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceEmbed J z ∈ sAxialSphere (sliceEmbed I z) :=
  ⟨by rw [re_sliceEmbed hJ, re_sliceEmbed hI], by rw [norm_sliceEmbed hJ, norm_sliceEmbed hI]⟩

/-- For $I, J \in \mathbb{S}$ and $z \in \mathbb{C}$, $\iota_J(\bar{z}) \in [\iota_I(z)]$. -/
theorem sliceEmbed_star_mem_sAxialSphere_sliceEmbed {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (z : ℂ) :
    sliceEmbed J (star z) ∈ sAxialSphere (sliceEmbed I z) := by
  rw [← star_sliceEmbed hJ]
  exact (sAxialSphere_eq_of_mem (sliceEmbed_mem_sAxialSphere_sliceEmbed hI hJ z)) ▸
    star_mem_sAxialSphere (sliceEmbed J z)

private lemma re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [re_mul]
  ring

private lemma conj_mem_sAxialSphere {p u : ℍ} (hu : u ≠ 0) :
    u * p * u⁻¹ ∈ sAxialSphere p := by
  have hnorm0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  refine ⟨?_, ?_⟩
  · rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  · rw [norm_mul, norm_mul, norm_inv, mul_comm ‖u‖ ‖p‖, mul_assoc, mul_inv_cancel₀ hnorm0, mul_one]

/-- **Ostrowski's conjugacy theorem (unit-norm form)**: $q \in [p]$ if and only if $q = u p u^{-1}$
for some unit-norm quaternion $u \in \mathbb{H}$ with $\|u\| = 1$. -/
theorem mem_sAxialSphere_iff_exists_norm_one_conj {p q : ℍ} :
    q ∈ sAxialSphere p ↔ ∃ u : ℍ, ‖u‖ = 1 ∧ u * p * u⁻¹ = q := by
  constructor
  · intro hq
    obtain ⟨I, hI, hp⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed p
    obtain ⟨J, hJ, hJq⟩ := mem_sAxialSphere_iff_exists_imaginaryUnitSphere.mp hq
    obtain ⟨u, hu1, hconj⟩ := exists_norm_one_conj_imaginaryUnitSphere hI hJ
    have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    refine ⟨u, hu1, ?_⟩
    calc u * p * u⁻¹ = u * sliceEmbed I ⟨p.re, ‖p.im‖⟩ * u⁻¹ := by rw [hp]
      _ = sliceEmbed J ⟨p.re, ‖p.im‖⟩ := conj_sliceEmbed_of_conj_eq hu0 hconj _
      _ = q := hJq
  · rintro ⟨u, hu1, rfl⟩
    exact conj_mem_sAxialSphere fun h0 ↦ by simp [h0] at hu1

/-- **Ostrowski's conjugacy theorem (unit group form)**: $q \in [p]$ if and only if $q = u p u^{-1}$
for some unit $u \in \mathbb{H}^\times$. -/
theorem mem_sAxialSphere_iff_exists_isUnit_conj {p q : ℍ} :
    q ∈ sAxialSphere p ↔ ∃ u : ℍˣ, (u : ℍ) * p * ↑u⁻¹ = q := by
  constructor
  · intro hq
    obtain ⟨u, hu1, rfl⟩ := mem_sAxialSphere_iff_exists_norm_one_conj.mp hq
    have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    exact ⟨Units.mk0 u hu0, by simp⟩
  · rintro ⟨u, rfl⟩
    simpa [Units.val_inv_eq_inv_val] using conj_mem_sAxialSphere u.ne_zero

/-- Every axial $2$-sphere $[p]$ is closed in $\mathbb{H}$. -/
theorem isClosed_sAxialSphere (p : ℍ) : IsClosed (sAxialSphere p) :=
  (isClosed_eq continuous_re continuous_const).inter
    (isClosed_eq continuous_norm continuous_const)

/-- Every axial $2$-sphere $[p]$ is compact in $\mathbb{H}$. -/
theorem isCompact_sAxialSphere (p : ℍ) : IsCompact (sAxialSphere p) :=
  (isCompact_closedBall (0 : ℍ) ‖p‖).of_isClosed_subset (isClosed_sAxialSphere p)
    fun q hq ↦ by simp [Metric.mem_closedBall, dist_zero_right, hq.2]

/-- A subset $U \subseteq \mathbb{H}$ is *axially symmetric* if it is saturated by axial
$2$-spheres: $p \in U \implies [p] \subseteq U$. -/
def IsAxiallySymmetric (U : Set ℍ) : Prop :=
  ∀ ⦃p : ℍ⦄, p ∈ U → sAxialSphere p ⊆ U

/-- Definitional unfolding of `Quaternion.IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_def (U : Set ℍ) :
    IsAxiallySymmetric U = ∀ ⦃p : ℍ⦄, p ∈ U → sAxialSphere p ⊆ U :=
  rfl

/-- Characterization of axial symmetry by saturation under axial $2$-spheres. -/
@[simp, grind =]
theorem isAxiallySymmetric_iff {U : Set ℍ} :
    IsAxiallySymmetric U ↔ ∀ p ∈ U, sAxialSphere p ⊆ U :=
  Iff.rfl

/-- The empty set is axially symmetric. -/
theorem isAxiallySymmetric_empty : IsAxiallySymmetric (∅ : Set ℍ) :=
  fun _ hp ↦ hp.elim

/-- The whole quaternion space $\mathbb{H}$ is axially symmetric. -/
theorem isAxiallySymmetric_univ : IsAxiallySymmetric (Set.univ : Set ℍ) :=
  fun _ _ _ _ ↦ trivial

/-- Binary unions of axially symmetric sets are axially symmetric. -/
theorem IsAxiallySymmetric.union {U V : Set ℍ}
    (hU : IsAxiallySymmetric U) (hV : IsAxiallySymmetric V) :
    IsAxiallySymmetric (U ∪ V) := by
  rintro p (hp | hp) q hq
  · exact Or.inl (hU hp hq)
  · exact Or.inr (hV hp hq)

/-- Binary intersections of axially symmetric sets are axially symmetric. -/
theorem IsAxiallySymmetric.inter {U V : Set ℍ}
    (hU : IsAxiallySymmetric U) (hV : IsAxiallySymmetric V) :
    IsAxiallySymmetric (U ∩ V) :=
  fun _ hp _ hq ↦ ⟨hU hp.1 hq, hV hp.2 hq⟩

/-- Complements of axially symmetric sets are axially symmetric. -/
theorem IsAxiallySymmetric.compl {U : Set ℍ} (hU : IsAxiallySymmetric U) :
    IsAxiallySymmetric Uᶜ :=
  fun _ hp _ hq hqU ↦ hp (hU hqU (mem_sAxialSphere_comm.mp hq))

/-- Arbitrary unions of families of axially symmetric sets are axially symmetric. -/
theorem IsAxiallySymmetric.sUnion {𝒮 : Set (Set ℍ)}
    (h𝒮 : ∀ U ∈ 𝒮, IsAxiallySymmetric U) :
    IsAxiallySymmetric (⋃₀ 𝒮) := by
  rintro p ⟨U, hU𝒮, hpU⟩ q hq
  exact ⟨U, hU𝒮, h𝒮 U hU𝒮 hpU hq⟩

/-- Indexed unions of axially symmetric sets are axially symmetric. -/
theorem IsAxiallySymmetric.iUnion {ι : Type*} {U : ι → Set ℍ}
    (hU : ∀ i, IsAxiallySymmetric (U i)) :
    IsAxiallySymmetric (⋃ i, U i) := by
  intro p hp q hq
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
  exact Set.mem_iUnion.mpr ⟨i, hU i hpi hq⟩

/-- Every axial $2$-sphere $[p]$ is axially symmetric. -/
theorem isAxiallySymmetric_sAxialSphere (p : ℍ) : IsAxiallySymmetric (sAxialSphere p) :=
  fun _ hq _ hr ↦ (sAxialSphere_eq_of_mem hq ▸ hr)

private lemma dist_coe_real_eq_of_mem_sAxialSphere {p q : ℍ}
    (hq : q ∈ sAxialSphere p) (c : ℝ) : dist q (c : ℍ) = dist p (c : ℍ) := by
  obtain ⟨u, hu1, rfl⟩ := mem_sAxialSphere_iff_exists_norm_one_conj.mp hq
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  have hsub : u * p * u⁻¹ - (c : ℍ) = u * (p - (c : ℍ)) * u⁻¹ := by
    rw [mul_sub, sub_mul, ← coe_commutes c u, mul_assoc (c : ℍ) u u⁻¹, mul_inv_cancel₀ hu0,
      mul_one]
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_mul, norm_mul, norm_inv, hu1, inv_one, one_mul,
    mul_one]

/-- Every open ball centered on the real axis $\mathbb{R} \subseteq \mathbb{H}$ is axially
symmetric. -/
theorem isAxiallySymmetric_ball_coe_real (c R : ℝ) :
    IsAxiallySymmetric (Metric.ball (c : ℍ) R) := by
  intro p hp q hq
  simpa only [Metric.mem_ball, dist_coe_real_eq_of_mem_sAxialSphere hq c] using hp

/-- Every closed ball centered on the real axis $\mathbb{R} \subseteq \mathbb{H}$ is axially
symmetric. -/
theorem isAxiallySymmetric_closedBall_coe_real (c R : ℝ) :
    IsAxiallySymmetric (Metric.closedBall (c : ℍ) R) := by
  intro p hp q hq
  simpa only [Metric.mem_closedBall, dist_coe_real_eq_of_mem_sAxialSphere hq c] using hp

/-- Non-tautology witness: the singleton $\{\mathbf{i}\}$ is not axially symmetric in
$\mathbb{H}$. -/
theorem not_isAxiallySymmetric_singleton_imI :
    ¬ IsAxiallySymmetric {(⟨0, 1, 0, 0⟩ : ℍ)} := by
  intro h
  have hj : (⟨0, 0, 1, 0⟩ : ℍ) ∈ sAxialSphere ⟨0, 1, 0, 0⟩ := by
    rw [sAxialSphere_imI_eq_imaginaryUnitSphere]
    exact imJ_mem_imaginaryUnitSphere
  have heq : (⟨0, 0, 1, 0⟩ : ℍ) = ⟨0, 1, 0, 0⟩ := h (Set.mem_singleton _) hj
  exact zero_ne_one (congrArg QuaternionAlgebra.imI heq)

end AxialSpheres

end Quaternion
