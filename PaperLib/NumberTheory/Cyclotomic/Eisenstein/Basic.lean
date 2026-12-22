module

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.NumberTheory.Zsqrtd.GaussDivision

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Arithmetic of the Eisenstein Integers $\mathbb{Z}[\omega]$

This module develops the complex lattice geometry, norm-Euclidean structure, unit classification,
rational prime splitting, and constructive norm-factorization arithmetic of the ring of Eisenstein
integers $\mathbb{Z}[\omega] = \mathrm{QuadraticAlgebra}\,\mathbb{Z}\,(-1)\,(-1)$ (`EisensteinInt`):

1. **Complex lattice embedding and planar area bridge**:
   the primitive cube root of unity $\omega_{\mathbb{C}} = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$
   (`PaperLib.EisensteinInt.omegaComplex`), the injective ring homomorphism
   `PaperLib.EisensteinInt.toComplex : EisensteinInt →+* ℂ` respecting conjugation and equating
   $\lVert \mathrm{toComplex}(z) \rVert^2$ with $N_{\mathbb{Z}[\omega]}(z)$, and the signed-area
   quantization theorem showing every polygon with vertices in $\mathbb{Z}[\omega] \subset
   \mathbb{C}$ has oriented area in $\frac{\sqrt{3}}{4}\mathbb{Z}$.
2. **Euclidean domain, UFD, and $6$-unit classification**:
   the explicit $\mathbb{Z}$-algebra isomorphism `PaperLib.EisensteinInt.equivOmegaOrder` with
   `QuadraticAlgebra.OmegaOrder 1 (-3)`, norm-Euclidean division
   (`PaperLib.EisensteinInt.eisensteinDiv`, `PaperLib.EisensteinInt.eisensteinMod`, scoped
   `EuclideanDomain` and `UniqueFactorizationMonoid` instances sharing `EisensteinInt`'s existing
   `CommRing`), and exact classification of units as the six roots of unity
   $\{\pm 1, \pm\omega, \pm(1 + \omega)\}$.
3. **Prime splitting and constructive norm peeling**:
   inert primes $p \equiv 2 \pmod{3}$ (yielding even $p$-adic valuation of $N(z)$ for $z \ne 0$),
   the ramified prime $3 = (1 - \omega)(1 - \overline{\omega})$, split primes $p \equiv 1 \pmod{3}$
   via quadratic reciprocity for $\bigl(\frac{-3}{p}\bigr) = 1$, and the constructive norm-peeling
   theorem factoring any $w \in \mathbb{Z}[\omega]$ of norm $c_1 c_2$ whenever $c_1 = r^2 t$ with no
   prime $p \equiv 2 \pmod{3}$ dividing $t$.

## Main declarations

- `PaperLib.EisensteinInt.omegaComplex`, `PaperLib.EisensteinInt.toComplex`,
  `PaperLib.EisensteinInt.det_toComplex`,
  `PaperLib.EisensteinInt.signedArea_map_planeToComplexL2_symm_of_mem_range_toComplex`: complex
  embedding of $\mathbb{Z}[\omega]$, norm/distance compatibility, and
  $\frac{\sqrt{3}}{4}\mathbb{Z}$-quantized polygonal area.
- `PaperLib.EisensteinInt.equivOmegaOrder`, `PaperLib.EisensteinInt.eisensteinDiv`,
  `PaperLib.EisensteinInt.eisensteinMod`, `PaperLib.EisensteinInt.instEuclideanDomain`,
  `PaperLib.EisensteinInt.uniqueFactorizationMonoid`,
  `PaperLib.EisensteinInt.instUniqueFactorizationMonoid`,
  `PaperLib.EisensteinInt.isUnit_iff_eisensteinNorm_eq_one`,
  `PaperLib.EisensteinInt.isUnit_iff_mem_six_roots`: Euclidean division, unique factorization, and
  the six units of $\mathbb{Z}[\omega]$.
- `PaperLib.EisensteinInt.irreducible_of_eisensteinNorm_eq_prime`,
  `PaperLib.EisensteinInt.prime_of_eisensteinNorm_eq_prime`,
  `PaperLib.EisensteinInt.norm_ne_prime_of_mod_three_eq_two`,
  `PaperLib.EisensteinInt.irreducible_of_mod_three_eq_two`,
  `PaperLib.EisensteinInt.prime_of_mod_three_eq_two`,
  `PaperLib.EisensteinInt.even_factorization_eisensteinNorm_of_mod_three_eq_two`,
  `PaperLib.EisensteinInt.three_eq_one_sub_omega_mul_one_sub_star_omega`,
  `PaperLib.EisensteinInt.exists_eisensteinNorm_eq_three`,
  `PaperLib.EisensteinInt.exists_eisensteinNorm_eq_prime_of_mod_three_eq_one`,
  `PaperLib.EisensteinInt.exists_factor_of_eisensteinNorm_eq_mul`: rational prime splitting in
  $\mathbb{Z}[\omega]$ and constructive norm-factorization peeling.

## References

* Christian Aebi, Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*,
  arXiv:2401.08827 (2024) (source licensed under CC BY 4.0).
-/

public section

open EisensteinInt

namespace PaperLib.EisensteinInt

/-! ### Complex lattice embedding and planar signed-area quantization -/

section ComplexEmbedding

/-- The primitive cube root of unity $\omega_{\mathbb{C}} = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$
in $\mathbb{C}$. -/
noncomputable def omegaComplex : ℂ :=
  ⟨-(1 / 2), Real.sqrt 3 / 2⟩

/-- Definitional unfolding of `PaperLib.EisensteinInt.omegaComplex`. -/
theorem omegaComplex_def : omegaComplex = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by rfl

/-- Real part of `PaperLib.EisensteinInt.omegaComplex`. -/
@[simp, grind =]
theorem omegaComplex_re : omegaComplex.re = -(1 / 2) := by rfl

/-- Imaginary part of `PaperLib.EisensteinInt.omegaComplex`. -/
@[simp, grind =]
theorem omegaComplex_im : omegaComplex.im = Real.sqrt 3 / 2 := by rfl

/-- The complex root $\omega_{\mathbb{C}}$ satisfies $\omega_{\mathbb{C}}^2 + \omega_{\mathbb{C}} +
1 = 0$. -/
theorem omegaComplex_sq_add_omegaComplex_add_one :
    omegaComplex ^ 2 + omegaComplex + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.mul_re, omegaComplex_re, omegaComplex_im,
      Complex.one_re, Complex.zero_re]
    linarith
  · simp only [sq, Complex.add_im, Complex.mul_im, omegaComplex_re, omegaComplex_im,
      Complex.one_im, Complex.zero_im]
    ring

/-- The complex root $\omega_{\mathbb{C}}$ has squared modulus $1$. -/
@[simp]
theorem normSq_omegaComplex : Complex.normSq omegaComplex = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.normSq_apply, omegaComplex_re, omegaComplex_im]
  linarith

/-- Canonical ring embedding $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$ sending
$\omega \mapsto \omega_{\mathbb{C}} = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$. -/
noncomputable def toComplex : EisensteinInt →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1)
    ⟨omegaComplex, by
      simp only [neg_smul, one_smul]
      linear_combination omegaComplex_sq_add_omegaComplex_add_one⟩).toRingHom

/-- Definitional unfolding of `PaperLib.EisensteinInt.toComplex`. -/
theorem toComplex_def :
    toComplex =
      (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1)
        ⟨omegaComplex, by
          simp only [neg_smul, one_smul]
          linear_combination omegaComplex_sq_add_omegaComplex_add_one⟩).toRingHom := by rfl

/-- Coordinate expansion `toComplex z = (z.re : ℂ) + (z.im : ℂ) * omegaComplex`. -/
theorem toComplex_apply (z : EisensteinInt) :
    toComplex z = (z.re : ℂ) + (z.im : ℂ) * omegaComplex := by
  simp [toComplex_def, zsmul_eq_mul]

/-- Evaluation of `PaperLib.EisensteinInt.toComplex` on `⟨a, b⟩`. -/
@[simp, grind =]
theorem toComplex_mk (a b : ℤ) :
    toComplex ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * omegaComplex :=
  toComplex_apply ⟨a, b⟩

/-- `PaperLib.EisensteinInt.toComplex` maps `QuadraticAlgebra.omega` to
`PaperLib.EisensteinInt.omegaComplex`. -/
@[simp, grind =]
theorem toComplex_omega :
    toComplex (QuadraticAlgebra.omega : EisensteinInt) = omegaComplex := by
  simp [toComplex_apply]

/-- Real part of `PaperLib.EisensteinInt.toComplex z`. -/
@[simp, grind =]
theorem toComplex_re (z : EisensteinInt) :
    (toComplex z).re = (z.re : ℝ) - (z.im : ℝ) / 2 := by
  rw [toComplex_apply]
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    omegaComplex_re, omegaComplex_im, zero_mul, sub_zero]
  ring

/-- Imaginary part of `PaperLib.EisensteinInt.toComplex z`. -/
@[simp, grind =]
theorem toComplex_im (z : EisensteinInt) :
    (toComplex z).im = (z.im : ℝ) * Real.sqrt 3 / 2 := by
  rw [toComplex_apply]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    omegaComplex_im, omegaComplex_re, zero_mul, add_zero, zero_add]
  ring

/-- `PaperLib.EisensteinInt.toComplex` intertwines quadratic conjugation with complex
conjugation. -/
@[simp, grind =]
theorem toComplex_star (z : EisensteinInt) :
    toComplex (star z) = star (toComplex z) := by
  apply Complex.ext
  · simp only [toComplex_re, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, neg_mul,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Complex.star_def, Complex.conj_re]
    ring
  · simp only [toComplex_im, QuadraticAlgebra.im_star, Int.cast_neg, neg_mul, Complex.star_def,
      Complex.conj_im]
    ring

/-- The complex lattice embedding `PaperLib.EisensteinInt.toComplex` is injective. -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro z w h
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have him : (z.im : ℝ) = (w.im : ℝ) := by
    have h1 := congrArg Complex.im h
    simp only [toComplex_im] at h1
    linarith [mul_right_cancel₀ hs
      (by linarith : (z.im : ℝ) * Real.sqrt 3 = (w.im : ℝ) * Real.sqrt 3)]
  have himZ : z.im = w.im := Int.cast_injective him
  have hre : (z.re : ℝ) = (w.re : ℝ) := by
    have h1 := congrArg Complex.re h
    simp only [toComplex_re, him] at h1
    linarith
  exact QuadraticAlgebra.ext (Int.cast_injective hre) himZ

/-- Equality criterion under `PaperLib.EisensteinInt.toComplex`. -/
@[simp, grind =]
theorem toComplex_inj {z w : EisensteinInt} : toComplex z = toComplex w ↔ z = w :=
  toComplex_injective.eq_iff

/-- Vanishing criterion under `PaperLib.EisensteinInt.toComplex`. -/
@[simp]
theorem toComplex_eq_zero_iff {z : EisensteinInt} : toComplex z = 0 ↔ z = 0 :=
  map_eq_zero_iff toComplex toComplex_injective

/-- The complex squared modulus `Complex.normSq (toComplex z)` equals `(eisensteinNorm z : ℝ)`. -/
@[simp, grind =]
theorem normSq_toComplex (z : EisensteinInt) :
    Complex.normSq (toComplex z) = (eisensteinNorm z : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.normSq_apply, toComplex_re, toComplex_im, eisensteinNorm_def]
  push_cast
  linear_combination (z.im : ℝ) ^ 2 / 4 * h3

/-- The squared complex norm `‖toComplex z‖ ^ 2` equals `(eisensteinNorm z : ℝ)`. -/
@[simp, grind =]
theorem norm_toComplex_sq (z : EisensteinInt) :
    ‖toComplex z‖ ^ 2 = (eisensteinNorm z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]

/-- The squared Euclidean distance between two Eisenstein lattice points equals their algebraic
norm difference. -/
@[simp, grind =]
theorem dist_sq_toComplex (z w : EisensteinInt) :
    dist (toComplex z) (toComplex w) ^ 2 = (eisensteinNorm (z - w) : ℝ) := by
  rw [dist_eq_norm, ← map_sub, norm_toComplex_sq]

/-- Algebraic norm invariance under conjugation in $\mathbb{Z}[\omega]$. -/
@[simp]
theorem eisensteinNorm_star (z : EisensteinInt) :
    eisensteinNorm (star z) = eisensteinNorm z := by
  simp only [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_star]

/-- Algebraic norm invariance under negation in $\mathbb{Z}[\omega]$. -/
@[simp]
theorem eisensteinNorm_neg (z : EisensteinInt) :
    eisensteinNorm (-z) = eisensteinNorm z := by
  simp only [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_neg]

/-- Algebraic norm of an integer cast `(n : EisensteinInt)` is `n ^ 2`. -/
@[simp]
theorem eisensteinNorm_intCast (n : ℤ) :
    eisensteinNorm (n : EisensteinInt) = n ^ 2 := by
  simp [eisensteinNorm_eq_norm]

/-- Algebraic norm of a natural-number cast `(n : EisensteinInt)` is `(n : ℤ) ^ 2`. -/
@[simp]
theorem eisensteinNorm_natCast (n : ℕ) :
    eisensteinNorm (n : EisensteinInt) = (n : ℤ) ^ 2 := by
  simp [eisensteinNorm_eq_norm]

/-- Planar $2 \times 2$ determinant of two Eisenstein integers embedded in $\mathbb{C}$ equals
$\frac{\sqrt{3}}{2}(z_{\mathrm{re}} w_{\mathrm{im}} - z_{\mathrm{im}} w_{\mathrm{re}})$. -/
theorem det_toComplex (z w : EisensteinInt) :
    (toComplex z).re * (toComplex w).im - (toComplex w).re * (toComplex z).im =
      ((z.re * w.im - z.im * w.re : ℤ) : ℝ) * Real.sqrt 3 / 2 := by
  simp only [toComplex_re, toComplex_im, Int.cast_sub, Int.cast_mul]
  ring

section AreaQuantization

open scoped EuclideanGeometry

/-- Every polygon in $\mathbb{C}$ whose vertices belong to $\mathrm{range}(\mathrm{toComplex})$
pulls back under `EuclideanGeometry.planeToComplexL2.symm` to a planar polygon with oriented signed
area in $\frac{\sqrt{3}}{4}\mathbb{Z}$. -/
theorem signedArea_map_planeToComplexL2_symm_of_mem_range_toComplex {n : ℕ}
    {poly : Polygon ℂ n} (hpoly : ∀ i : Fin n, poly i ∈ Set.range toComplex) :
    ∃ k : ℤ,
      (poly.map EuclideanGeometry.planeToComplexL2.symm).signedArea
          EuclideanGeometry.stdPlaneOrientation =
        (k : ℝ) * Real.sqrt 3 / 4 := by
  choose z hz using hpoly
  refine ⟨∑ i : Fin n, ((z i).re * (z (finRotate n i)).im - (z i).im * (z (finRotate n i)).re), ?_⟩
  rw [Polygon.signedArea_stdPlaneOrientation_eq_complex_shoelace]
  have hterm : ∀ i : Fin n,
      (EuclideanGeometry.planeToComplexL2
          ((poly.map EuclideanGeometry.planeToComplexL2.symm) i)).re *
          (EuclideanGeometry.planeToComplexL2
            ((poly.map EuclideanGeometry.planeToComplexL2.symm) (finRotate n i))).im -
        (EuclideanGeometry.planeToComplexL2
          ((poly.map EuclideanGeometry.planeToComplexL2.symm) (finRotate n i))).re *
          (EuclideanGeometry.planeToComplexL2
            ((poly.map EuclideanGeometry.planeToComplexL2.symm) i)).im =
      (((z i).re * (z (finRotate n i)).im - (z i).im * (z (finRotate n i)).re : ℤ) : ℝ) *
        Real.sqrt 3 / 2 := by
    intro i
    simp only [Polygon.map_apply, LinearIsometryEquiv.apply_symm_apply, ← hz]
    exact det_toComplex (z i) (z (finRotate n i))
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul]
  push_cast
  ring

end AreaQuantization

end ComplexEmbedding

/-! ### Euclidean domain, unique factorization, and 6-unit classification -/

section EuclideanAndUnits

/-- Explicit $\mathbb{Z}$-algebra isomorphism between `PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3)`
(where the generator satisfies $\omega_1^2 = \omega_1 - 1$) and `EisensteinInt` (where $\omega^2 =
-1 - \omega$), sending $\omega_1 \mapsto -\omega$. -/
def equivOmegaOrder : PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3) ≃ₐ[ℤ] EisensteinInt :=
  QuadraticAlgebra.changeGeneratorEquiv (-1) (-1) (-1 : ℤˣ) 0 (by norm_num) (by norm_num)

/-- Definitional unfolding of `PaperLib.EisensteinInt.equivOmegaOrder`. -/
theorem equivOmegaOrder_def :
    equivOmegaOrder =
      QuadraticAlgebra.changeGeneratorEquiv (-1) (-1) (-1 : ℤˣ) 0 (by norm_num) (by norm_num) := by
  rfl

/-- Coordinate evaluation of `PaperLib.EisensteinInt.equivOmegaOrder`. -/
@[simp, grind =]
theorem equivOmegaOrder_apply (x y : ℤ) :
    equivOmegaOrder ⟨x, y⟩ = ⟨x, -y⟩ := by
  ext <;> simp [equivOmegaOrder_def]

/-- Coordinate evaluation of `PaperLib.EisensteinInt.equivOmegaOrder.symm`. -/
@[simp, grind =]
theorem equivOmegaOrder_symm_apply (x y : ℤ) :
    equivOmegaOrder.symm ⟨x, y⟩ = ⟨x, -y⟩ := by
  ext <;> simp [equivOmegaOrder_def]

/-- `PaperLib.EisensteinInt.equivOmegaOrder` preserves the real coordinate. -/
@[simp]
theorem re_equivOmegaOrder (z : PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3)) :
    (equivOmegaOrder z).re = z.re := by
  cases z; simp

/-- `PaperLib.EisensteinInt.equivOmegaOrder` negates the imaginary coordinate. -/
@[simp]
theorem im_equivOmegaOrder (z : PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3)) :
    (equivOmegaOrder z).im = -z.im := by
  cases z; simp

/-- `PaperLib.EisensteinInt.equivOmegaOrder.symm` preserves the real coordinate. -/
@[simp]
theorem re_equivOmegaOrder_symm (z : EisensteinInt) :
    (equivOmegaOrder.symm z).re = z.re := by
  cases z; simp

/-- `PaperLib.EisensteinInt.equivOmegaOrder.symm` negates the imaginary coordinate. -/
@[simp]
theorem im_equivOmegaOrder_symm (z : EisensteinInt) :
    (equivOmegaOrder.symm z).im = -z.im := by
  cases z; simp

/-- `PaperLib.EisensteinInt.equivOmegaOrder` preserves algebraic norms. -/
@[simp]
theorem eisensteinNorm_equivOmegaOrder (z : PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3)) :
    eisensteinNorm (equivOmegaOrder z) = z.norm := by
  cases z
  rw [equivOmegaOrder_apply, eisensteinNorm_def, QuadraticAlgebra.norm_def]
  ring

/-- `PaperLib.EisensteinInt.equivOmegaOrder.symm` preserves algebraic norms. -/
@[simp]
theorem norm_equivOmegaOrder_symm (z : EisensteinInt) :
    (equivOmegaOrder.symm z).norm = eisensteinNorm z := by
  rw [← eisensteinNorm_equivOmegaOrder, AlgEquiv.apply_symm_apply]

/-- Sequential nearest-integer Euclidean quotient on $\mathbb{Z}[\omega]$ transported along
`PaperLib.EisensteinInt.equivOmegaOrder` from `QuadraticAlgebra.OmegaOrder.omegaDiv`. -/
def eisensteinDiv (x y : EisensteinInt) : EisensteinInt :=
  equivOmegaOrder (QuadraticAlgebra.OmegaOrder.omegaDiv
    (equivOmegaOrder.symm x) (equivOmegaOrder.symm y))

/-- Definitional unfolding of `PaperLib.EisensteinInt.eisensteinDiv`. -/
theorem eisensteinDiv_def (x y : EisensteinInt) :
    eisensteinDiv x y =
      equivOmegaOrder (QuadraticAlgebra.OmegaOrder.omegaDiv
        (equivOmegaOrder.symm x) (equivOmegaOrder.symm y)) := by rfl

/-- Dividing any Eisenstein integer by $0$ yields quotient $0$. -/
@[simp, grind =]
theorem eisensteinDiv_zero (x : EisensteinInt) : eisensteinDiv x 0 = 0 := by
  simp [eisensteinDiv_def]

/-- Sequential nearest-integer Euclidean remainder $x - y \cdot \mathrm{eisensteinDiv}(x, y)$ on
$\mathbb{Z}[\omega]$. -/
def eisensteinMod (x y : EisensteinInt) : EisensteinInt :=
  equivOmegaOrder (QuadraticAlgebra.OmegaOrder.omegaMod
    (equivOmegaOrder.symm x) (equivOmegaOrder.symm y))

/-- Definitional unfolding of `PaperLib.EisensteinInt.eisensteinMod`. -/
theorem eisensteinMod_def (x y : EisensteinInt) :
    eisensteinMod x y =
      equivOmegaOrder (QuadraticAlgebra.OmegaOrder.omegaMod
        (equivOmegaOrder.symm x) (equivOmegaOrder.symm y)) := by rfl

/-- Dividing any Eisenstein integer by $0$ leaves remainder $x$. -/
@[simp, grind =]
theorem eisensteinMod_zero (x : EisensteinInt) : eisensteinMod x 0 = x := by
  simp [eisensteinMod_def]

/-- Euclidean division identity $y \cdot \mathrm{eisensteinDiv}(x, y) +
\mathrm{eisensteinMod}(x, y) = x$ in $\mathbb{Z}[\omega]$. -/
@[simp, grind =]
theorem mul_eisensteinDiv_add_eisensteinMod (x y : EisensteinInt) :
    y * eisensteinDiv x y + eisensteinMod x y = x := by
  rw [eisensteinDiv_def, eisensteinMod_def]
  have h := QuadraticAlgebra.OmegaOrder.mul_omegaDiv_add_omegaMod
    (equivOmegaOrder.symm x) (equivOmegaOrder.symm y)
  have hmap := congrArg equivOmegaOrder h
  simpa only [map_add, map_mul, AlgEquiv.apply_symm_apply] using hmap

/-- For every nonzero $y \in \mathbb{Z}[\omega]$, the remainder `eisensteinMod x y` has strictly
smaller norm than $y$. -/
theorem eisensteinNorm_eisensteinMod_lt (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    eisensteinNorm (eisensteinMod x y) < eisensteinNorm y := by
  rw [eisensteinMod_def, eisensteinNorm_equivOmegaOrder, ← norm_equivOmegaOrder_symm y]
  exact QuadraticAlgebra.OmegaOrder.norm_omegaMod_lt (d := -3) (by decide) (by decide) (by decide)
    (equivOmegaOrder.symm x) (fun h0 ↦ hy (equivOmegaOrder.symm.injective (by simpa using h0)))

/-- Scoped norm-Euclidean domain instance on `EisensteinInt`, sharing `EisensteinInt`'s existing
`CommRing` instance (`toCommRing := inferInstance`) so there are zero `CommRing` diamonds. -/
scoped instance instEuclideanDomain : EuclideanDomain EisensteinInt where
  toCommRing := inferInstance
  quotient := eisensteinDiv
  quotient_zero := eisensteinDiv_zero
  remainder := eisensteinMod
  quotient_mul_add_remainder_eq := mul_eisensteinDiv_add_eisensteinMod
  r a b := (eisensteinNorm a).natAbs < (eisensteinNorm b).natAbs
  r_wellFounded := InvImage.wf (fun a : EisensteinInt ↦ (eisensteinNorm a).natAbs)
    WellFoundedRelation.wf
  remainder_lt a _ hb :=
    Int.natAbs_lt_natAbs_of_nonneg_of_lt (eisensteinNorm_nonneg _)
      (eisensteinNorm_eisensteinMod_lt a hb)
  mul_left_not_lt a b hb := by
    rw [eisensteinNorm_mul, Int.natAbs_mul, not_lt]
    have hpos : 0 < (eisensteinNorm b).natAbs := by
      have h0 : 0 ≤ eisensteinNorm b := eisensteinNorm_nonneg b
      have hne : eisensteinNorm b ≠ 0 := mt (eisensteinNorm_eq_zero_iff b).mp hb
      omega
    exact Nat.le_mul_of_pos_right _ hpos

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega]$ is a unique factorization domain. -/
theorem uniqueFactorizationMonoid : UniqueFactorizationMonoid EisensteinInt :=
  let _ : EuclideanDomain EisensteinInt := instEuclideanDomain
  inferInstance

/-- Scoped `UniqueFactorizationMonoid` instance on `EisensteinInt`. -/
scoped instance instUniqueFactorizationMonoid :
    UniqueFactorizationMonoid EisensteinInt :=
  uniqueFactorizationMonoid

/-- In $\mathbb{Z}[\omega]$, irreducible elements and prime elements coincide. -/
theorem irreducible_iff_prime {z : EisensteinInt} : Irreducible z ↔ Prime z :=
  let _ : UniqueFactorizationMonoid EisensteinInt := uniqueFactorizationMonoid
  UniqueFactorizationMonoid.irreducible_iff_prime

/-- An Eisenstein integer $z \in \mathbb{Z}[\omega]$ is a unit if and only if
$N_{\mathbb{Z}[\omega]}(z) = 1$. -/
theorem isUnit_iff_eisensteinNorm_eq_one (z : EisensteinInt) :
    IsUnit z ↔ eisensteinNorm z = 1 := by
  rw [eisensteinNorm_eq_norm, QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have hnn : 0 ≤ eisensteinNorm z := eisensteinNorm_nonneg z
  rw [eisensteinNorm_eq_norm] at hnn
  omega

/-- Exact classification of the unit group $\mathbb{Z}[\omega]^\times$: $z$ is a unit if and only
if $z \in \{1, -1, \omega, -\omega, 1 + \omega, -(1 + \omega)\}$. -/
theorem isUnit_iff_mem_six_roots (z : EisensteinInt) :
    IsUnit z ↔
      z ∈ ({1, -1, QuadraticAlgebra.omega, -QuadraticAlgebra.omega,
        1 + QuadraticAlgebra.omega, -(1 + QuadraticAlgebra.omega)} : Finset EisensteinInt) := by
  rw [isUnit_iff_eisensteinNorm_eq_one]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by
      rw [← four_mul_eisensteinNorm, hz, mul_one]
    have him_sq : z.im ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (2 * z.re - z.im)]
    have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
      have him_lo : -1 ≤ z.im := by nlinarith
      have him_hi : z.im ≤ 1 := by nlinarith
      omega
    rcases him_cases with him | him | him
    · have hre_sq : (2 * z.re + 1) ^ 2 = 1 := by rw [him] at h4; linarith
      have hre_cases : z.re = -1 ∨ z.re = 0 := by
        have h1 : 2 * z.re + 1 = 1 ∨ 2 * z.re + 1 = -1 := sq_eq_one_iff.mp hre_sq
        omega
      rcases hre_cases with hre | hre
      · iterate 5 right
        ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      · right; right; right; left
        ext <;> simp [hre, him]
    · have hre_sq : z.re ^ 2 = 1 := by rw [him] at h4; linarith
      rcases sq_eq_one_iff.mp hre_sq with hre | hre
      · left; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      · right; left; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · have hre_sq : (2 * z.re - 1) ^ 2 = 1 := by rw [him] at h4; linarith
      have hre_cases : z.re = 0 ∨ z.re = 1 := by
        have h1 : 2 * z.re - 1 = 1 ∨ 2 * z.re - 1 = -1 := sq_eq_one_iff.mp hre_sq
        omega
      rcases hre_cases with hre | hre
      · right; right; left
        ext <;> simp [hre, him]
      · right; right; right; right; left
        ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [eisensteinNorm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

end EuclideanAndUnits

/-! ### Prime splitting and constructive norm-peeling factorization -/

section PrimeSplitting

/-- Any Eisenstein integer whose algebraic norm is a rational prime $p$ is irreducible in
$\mathbb{Z}[\omega]$. -/
theorem irreducible_of_eisensteinNorm_eq_prime {z : EisensteinInt} {p : ℕ} (hp : p.Prime)
    (hz : eisensteinNorm z = p) : Irreducible z := by
  refine PaperLib.QuadraticAlgebra.irreducible_of_prime_norm ?_
  rw [← eisensteinNorm_eq_norm, hz]
  exact Nat.prime_iff_prime_int.mp hp

/-- Any Eisenstein integer whose algebraic norm is a rational prime $p$ is prime in
$\mathbb{Z}[\omega]$. -/
theorem prime_of_eisensteinNorm_eq_prime {z : EisensteinInt} {p : ℕ} (hp : p.Prime)
    (hz : eisensteinNorm z = p) : Prime z :=
  irreducible_iff_prime.mp (irreducible_of_eisensteinNorm_eq_prime hp hz)

/-- No Eisenstein integer has norm congruent to $2 \pmod{3}$; in particular, no $z \in
\mathbb{Z}[\omega]$ has norm $p$ for a prime $p \equiv 2 \pmod{3}$. -/
theorem norm_ne_prime_of_mod_three_eq_two {p : ℕ} (hp3 : p % 3 = 2) (z : EisensteinInt) :
    eisensteinNorm z ≠ p := by
  intro h
  have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 4 * (p : ℤ) := by
    rw [← four_mul_eisensteinNorm, h]
  have hmod : ((2 * z.re - z.im) ^ 2) % 3 = 2 := by
    have h4mod : (4 * (p : ℤ)) % 3 = 2 := by omega
    have h3mod : ((2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2) % 3 = ((2 * z.re - z.im) ^ 2) % 3 := by
      omega
    linarith [h4 ▸ h4mod]
  set r : ℤ := (2 * z.re - z.im) % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr3 : r < 3 := Int.emod_lt_of_pos _ (by decide)
  have hsq : ((2 * z.re - z.im) ^ 2) % 3 = (r ^ 2) % 3 := by
    simp [r, sq, Int.mul_emod]
  rw [hsq] at hmod
  interval_cases r <;> omega

/-- Every rational prime $p \equiv 2 \pmod{3}$ remains irreducible in $\mathbb{Z}[\omega]$. -/
theorem irreducible_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) :
    Irreducible (p : EisensteinInt) := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rw [isUnit_iff_eisensteinNorm_eq_one, eisensteinNorm_natCast]
    nlinarith
  · have hmul : (eisensteinNorm a).natAbs * (eisensteinNorm b).natAbs = p ^ 2 := by
      zify
      rw [abs_of_nonneg (eisensteinNorm_nonneg a), abs_of_nonneg (eisensteinNorm_nonneg b),
        ← eisensteinNorm_mul, ← hab, eisensteinNorm_natCast]
    rcases (Nat.dvd_prime_pow hp).mp ⟨(eisensteinNorm b).natAbs, hmul.symm⟩ with ⟨k, hk2, hka⟩
    have ha_nn := eisensteinNorm_nonneg a
    have hb_nn := eisensteinNorm_nonneg b
    interval_cases k
    · left
      rw [isUnit_iff_eisensteinNorm_eq_one]
      have hka1 : (eisensteinNorm a).natAbs = 1 := by simpa using hka
      omega
    · exfalso
      apply norm_ne_prime_of_mod_three_eq_two hp3 a
      have hkap : (eisensteinNorm a).natAbs = p := by simpa using hka
      omega
    · right
      rw [isUnit_iff_eisensteinNorm_eq_one]
      have h1 : (eisensteinNorm a).natAbs = p ^ 2 := by simpa using hka
      have hb1 : (eisensteinNorm b).natAbs = 1 := by
        rw [h1] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa [mul_one] using hmul)
      omega

/-- Every rational prime $p \equiv 2 \pmod{3}$ remains prime in $\mathbb{Z}[\omega]$. -/
theorem prime_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) :
    Prime (p : EisensteinInt) :=
  irreducible_iff_prime.mp (irreducible_of_mod_three_eq_two hp hp3)

private lemma natCast_dvd_star_iff (p : ℕ) (z : EisensteinInt) :
    (p : EisensteinInt) ∣ star z ↔ (p : EisensteinInt) ∣ z := by
  have hcast : (p : EisensteinInt) = algebraMap ℤ EisensteinInt (p : ℤ) := by
    rw [Algebra.algebraMap_eq_smul_one, zsmul_one, Int.cast_natCast]
  rw [hcast, QuadraticAlgebra.algebraMap_dvd_iff, QuadraticAlgebra.algebraMap_dvd_iff]
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, dvd_neg, neg_one_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Int.dvd_add_left (dvd_neg.mpr h2)).mp h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨dvd_add h1 (dvd_neg.mpr h2), h2⟩⟩

/-- **Even valuation theorem for inert primes**: if $z \in \mathbb{Z}[\omega]$ is nonzero and
$p \equiv 2 \pmod{3}$ is prime, then the $p$-adic valuation of $N_{\mathbb{Z}[\omega]}(z)$ is
even. -/
theorem even_factorization_eisensteinNorm_of_mod_three_eq_two {z : EisensteinInt} (hz : z ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) :
    Even ((eisensteinNorm z).natAbs.factorization p) := by
  suffices h : ∀ (n : ℕ) (z : EisensteinInt),
      z ≠ 0 → (eisensteinNorm z).natAbs = n → Even (n.factorization p) from
    h _ z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hn
    have hn_pos : 0 < n := by
      rw [← hn]
      have hpos : 0 < eisensteinNorm z :=
        lt_of_le_of_ne (eisensteinNorm_nonneg z)
          (Ne.symm ((eisensteinNorm_eq_zero_iff z).not.mpr hz))
      omega
    by_cases hdvd : p ∣ n
    · have hpdvd_norm : (p : ℤ) ∣ eisensteinNorm z := by
        rw [← Int.natAbs_of_nonneg (eisensteinNorm_nonneg z), Int.natCast_dvd_natCast]
        simpa [hn] using hdvd
      have hpdvd_mul : (p : EisensteinInt) ∣ z * star z := by
        have hcast : ((eisensteinNorm z : ℤ) : EisensteinInt) = z * star z := by
          rw [eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
          simp
        rw [← hcast]
        obtain ⟨k, hk⟩ := hpdvd_norm
        refine ⟨(k : EisensteinInt), ?_⟩
        exact_mod_cast hk
      have hp_prime := prime_of_mod_three_eq_two hp hp3
      have hpdvd_z : (p : EisensteinInt) ∣ z := by
        rcases hp_prime.dvd_or_dvd hpdvd_mul with h | h
        · exact h
        · exact (natCast_dvd_star_iff p z).mp h
      obtain ⟨w, rfl⟩ := hpdvd_z
      have hw0 : w ≠ 0 := right_ne_zero_of_mul hz
      have hnw : n = p ^ 2 * (eisensteinNorm w).natAbs := by
        rw [← hn]
        zify
        rw [abs_of_nonneg (eisensteinNorm_nonneg _), abs_of_nonneg (eisensteinNorm_nonneg w),
          eisensteinNorm_mul, eisensteinNorm_natCast]
      have hlt : (eisensteinNorm w).natAbs < n := by
        rw [hnw]
        have hp2 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        have hwnz : 0 < (eisensteinNorm w).natAbs := by
          have := (eisensteinNorm_eq_zero_iff w).not.mpr hw0
          have := eisensteinNorm_nonneg w
          omega
        nlinarith
      have hfact : n.factorization p = 2 + (eisensteinNorm w).natAbs.factorization p := by
        have hwnz : (eisensteinNorm w).natAbs ≠ 0 := by
          have := (eisensteinNorm_eq_zero_iff w).not.mpr hw0
          have := eisensteinNorm_nonneg w
          omega
        rw [hnw, Nat.factorization_mul (pow_pos hp.pos 2).ne' hwnz, FunLike.coe_add, Pi.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same]
      rw [hfact]
      exact Even.add ⟨1, rfl⟩ (ih _ hlt w hw0 rfl)
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩

/-- Ramified prime $3$ factors in $\mathbb{Z}[\omega]$ as $(1 - \omega)(1 - \overline{\omega})$. -/
theorem three_eq_one_sub_omega_mul_one_sub_star_omega :
    (3 : EisensteinInt) =
      (1 - QuadraticAlgebra.omega) * (1 - star QuadraticAlgebra.omega) := by
  decide

/-- There exists a prime Eisenstein integer of algebraic norm $3$ (namely $1 - \omega$). -/
theorem exists_eisensteinNorm_eq_three :
    ∃ π : EisensteinInt, eisensteinNorm π = 3 ∧ Prime π := by
  refine ⟨1 - QuadraticAlgebra.omega, ?_, ?_⟩
  · simp [eisensteinNorm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · exact prime_of_eisensteinNorm_eq_prime Nat.prime_three
      (by simp [eisensteinNorm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])

/-- Every rational prime $p \equiv 1 \pmod{3}$ splits in $\mathbb{Z}[\omega]$: there exists a
prime $\pi \in \mathbb{Z}[\omega]$ with $N_{\mathbb{Z}[\omega]}(\pi) = p$. -/
theorem exists_eisensteinNorm_eq_prime_of_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    ∃ π : EisensteinInt, eisensteinNorm π = p ∧ Prime π := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp3
  have hp_three : p ≠ 3 := by intro h; subst h; norm_num at hp3
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have hleg3 : legendreSym 3 p = 1 := by
    rw [legendreSym.mod, show ((p : ℤ) % (3 : ℕ)) = 1 by exact_mod_cast hp3]
    exact legendreSym.at_one 3
  have hleg_neg3 : legendreSym p (-3) = 1 := by
    rw [show (-3 : ℤ) = -1 * ((3 : ℕ) : ℤ) by ring, legendreSym.mul,
      legendreSym.at_neg_one hp2]
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with h4 | h4
    · rw [ZMod.χ₄_nat_one_mod_four h4,
        ← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (3 : ℕ) ≠ 2),
        hleg3, mul_one]
    · rw [ZMod.χ₄_nat_three_mod_four h4,
        legendreSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) h4,
        hleg3]
      norm_num
  have hm3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ -3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-3) p).mp h0
    have hle : p ≤ 3 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) (dvd_neg.mp hdvd))
    have := hp.two_le
    omega
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p hm3_ne).mp hleg_neg3
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  have hdvd_sq : (p : ℤ) ∣ a ^ 2 + 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha, sq, ← hx]
    norm_num
  have hid :
      (⟨a + 1, 2⟩ : EisensteinInt) * ⟨a - 1, -2⟩ = ⟨a ^ 2 + 3, 0⟩ := by
    ext <;> simp <;> ring
  have hpdvd_prod :
      (p : EisensteinInt) ∣ (⟨a + 1, 2⟩ : EisensteinInt) * ⟨a - 1, -2⟩ := by
    rw [hid]
    obtain ⟨k, hk⟩ := hdvd_sq
    refine ⟨⟨k, 0⟩, ?_⟩
    ext <;> simp [hk]
  have hp_not_dvd_left : ¬ (p : EisensteinInt) ∣ (⟨a + 1, 2⟩ : EisensteinInt) := by
    have hcast : (p : EisensteinInt) = algebraMap ℤ EisensteinInt (p : ℤ) := by
      rw [Algebra.algebraMap_eq_smul_one, zsmul_one, Int.cast_natCast]
    rw [hcast, QuadraticAlgebra.algebraMap_dvd_iff]
    rintro ⟨_, him⟩
    exact hp2 (Nat.le_antisymm (Int.ofNat_le.mp (Int.le_of_dvd (by decide) him)) hp.two_le)
  have hp_not_dvd_right : ¬ (p : EisensteinInt) ∣ (⟨a - 1, -2⟩ : EisensteinInt) := by
    have hcast : (p : EisensteinInt) = algebraMap ℤ EisensteinInt (p : ℤ) := by
      rw [Algebra.algebraMap_eq_smul_one, zsmul_one, Int.cast_natCast]
    rw [hcast, QuadraticAlgebra.algebraMap_dvd_iff]
    rintro ⟨_, him⟩
    exact hp2 (Nat.le_antisymm
      (Int.ofNat_le.mp (Int.le_of_dvd (by decide) (dvd_neg.mp him))) hp.two_le)
  have hp_not_prime : ¬ Prime (p : EisensteinInt) := fun hprime ↦
    (hprime.dvd_or_dvd hpdvd_prod).elim hp_not_dvd_left hp_not_dvd_right
  have hp_not_irred : ¬ Irreducible (p : EisensteinInt) :=
    mt irreducible_iff_prime.mp hp_not_prime
  have hp_not_unit : ¬ IsUnit (p : EisensteinInt) := by
    rw [isUnit_iff_eisensteinNorm_eq_one, eisensteinNorm_natCast]
    have := hp.two_le
    nlinarith
  have hp_reducible :
      ∃ u v : EisensteinInt, (p : EisensteinInt) = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    by_contra hcon
    exact hp_not_irred ⟨hp_not_unit, fun u v huv ↦ by
      by_contra! h
      exact hcon ⟨u, v, huv, h⟩⟩
  obtain ⟨π, ρ, hp_eq, hπ_nu, hρ_nu⟩ := hp_reducible
  have hmul : (eisensteinNorm π).natAbs * (eisensteinNorm ρ).natAbs = p ^ 2 := by
    zify
    rw [abs_of_nonneg (eisensteinNorm_nonneg π), abs_of_nonneg (eisensteinNorm_nonneg ρ),
      ← eisensteinNorm_mul, ← hp_eq, eisensteinNorm_natCast]
  have hπ_gt : 1 < (eisensteinNorm π).natAbs := by
    have hne1 : eisensteinNorm π ≠ 1 := mt (isUnit_iff_eisensteinNorm_eq_one π).mpr hπ_nu
    have hne0 : (eisensteinNorm π).natAbs ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hmul
      exact (pow_pos hp.pos 2).ne' hmul.symm
    have := eisensteinNorm_nonneg π
    omega
  have hρ_gt : 1 < (eisensteinNorm ρ).natAbs := by
    have hne1 : eisensteinNorm ρ ≠ 1 := mt (isUnit_iff_eisensteinNorm_eq_one ρ).mpr hρ_nu
    have hne0 : (eisensteinNorm ρ).natAbs ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      exact (pow_pos hp.pos 2).ne' hmul.symm
    have := eisensteinNorm_nonneg ρ
    omega
  rcases (Nat.dvd_prime_pow hp).mp ⟨(eisensteinNorm ρ).natAbs, hmul.symm⟩ with ⟨k, hk2, hka⟩
  have hπ_norm : eisensteinNorm π = p := by
    interval_cases k
    · exfalso; simp at hka; omega
    · have hkap : (eisensteinNorm π).natAbs = p := by simpa using hka
      have := eisensteinNorm_nonneg π
      omega
    · exfalso
      have h1 : (eisensteinNorm π).natAbs = p ^ 2 := by simpa using hka
      rw [h1] at hmul
      have hρ1 : (eisensteinNorm ρ).natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa [mul_one] using hmul)
      omega
  exact ⟨π, hπ_norm, prime_of_eisensteinNorm_eq_prime hp hπ_norm⟩

private lemma exists_eisensteinNorm_eq_prime_of_mod_three_ne_two {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 ≠ 2) : ∃ π : EisensteinInt, eisensteinNorm π = p ∧ Prime π := by
  have hmod : p % 3 = 0 ∨ p % 3 = 1 := by omega
  rcases hmod with h0 | h1
  · have hp3_eq : p = 3 :=
      ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide) |>.symm
    subst hp3_eq
    exact exists_eisensteinNorm_eq_three
  · exact exists_eisensteinNorm_eq_prime_of_mod_three_eq_one hp h1

private lemma dvd_sq_mul_peel {c₁ r t p : ℕ} (hfact : c₁ = r ^ 2 * t)
    (ht : ∀ q : ℕ, q.Prime → q ∣ t → q % 3 ≠ 2) (hp : p.Prime) (hpdvd : p ∣ c₁)
    (hp3 : p % 3 ≠ 2) :
    ∃ r' t' : ℕ, c₁ / p = r' ^ 2 * t' ∧ ∀ q : ℕ, q.Prime → q ∣ t' → q % 3 ≠ 2 := by
  by_cases hpt : p ∣ t
  · obtain ⟨t', ht'⟩ := hpt
    refine ⟨r, t', ?_, fun q hq hqt' ↦ ht q hq (dvd_trans hqt' ⟨p, by rw [ht', mul_comm]⟩)⟩
    rw [hfact, ht', mul_left_comm]
    exact Nat.mul_div_right _ hp.pos
  · have hpr2 : p ∣ r ^ 2 := (hp.dvd_mul.mp (hfact ▸ hpdvd)).resolve_right hpt
    obtain ⟨r', hr'⟩ := hp.dvd_of_dvd_pow hpr2
    refine ⟨r', p * t, ?_, fun q hq hqt' ↦ ?_⟩
    · rw [hfact, hr', show (p * r') ^ 2 * t = p * (r' ^ 2 * (p * t)) by ring]
      exact Nat.mul_div_right _ hp.pos
    · rcases hq.dvd_mul.mp hqt' with hqp | hqt
      · rwa [(Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one]
      · exact ht q hq hqt

private lemma exists_mul_factor_of_eisensteinNorm_eq_mul_aux :
    ∀ (c₁ : ℕ) (w : EisensteinInt) (c₂ r t : ℕ),
      0 < c₁ → 0 < c₂ → c₁ = r ^ 2 * t → (∀ p : ℕ, p.Prime → p ∣ t → p % 3 ≠ 2) →
      eisensteinNorm w = ((c₁ * c₂ : ℕ) : ℤ) →
      ∃ z₁ z₂ : EisensteinInt,
        eisensteinNorm z₁ = c₁ ∧ eisensteinNorm z₂ = c₂ ∧ z₁ * z₂ = w := by
  intro c₁
  induction c₁ using Nat.strong_induction_on with
  | ind c₁ ih =>
    intro w c₂ r t hc₁ hc₂ hfact ht hw
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc₁) with rfl | hc₁_gt
    · exact ⟨1, w, by simp, by simpa using hw, one_mul w⟩
    · set p : ℕ := c₁.minFac
      have hp : p.Prime := Nat.minFac_prime hc₁_gt.ne'
      have hpdvd : p ∣ c₁ := Nat.minFac_dvd c₁
      by_cases hp3 : p % 3 = 2
      · have hpt : ¬ p ∣ t := fun h ↦ absurd hp3 (ht p hp h)
        have hpr2 : p ∣ r ^ 2 := (hp.dvd_mul.mp (hfact ▸ hpdvd)).resolve_right hpt
        obtain ⟨r', hr'⟩ := hp.dvd_of_dvd_pow hpr2
        have hpdvd_norm : (p : ℤ) ∣ eisensteinNorm w := by
          rw [hw]
          exact_mod_cast dvd_mul_of_dvd_left hpdvd c₂
        have hw0 : w ≠ 0 := by
          intro h0
          rw [h0, eisensteinNorm_zero] at hw
          have : 0 < c₁ * c₂ := Nat.mul_pos hc₁ hc₂
          omega
        have hpdvd_mul : (p : EisensteinInt) ∣ w * star w := by
          have hcast : ((eisensteinNorm w : ℤ) : EisensteinInt) = w * star w := by
            rw [eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
            simp
          rw [← hcast]
          obtain ⟨k, hk⟩ := hpdvd_norm
          refine ⟨(k : EisensteinInt), ?_⟩
          exact_mod_cast hk
        have hpdvd_w : (p : EisensteinInt) ∣ w := by
          rcases (prime_of_mod_three_eq_two hp hp3).dvd_or_dvd hpdvd_mul with h | h
          · exact h
          · exact (natCast_dvd_star_iff p w).mp h
        obtain ⟨w', rfl⟩ := hpdvd_w
        have hc₁' : c₁ = p ^ 2 * (r' ^ 2 * t) := by rw [hfact, hr']; ring
        have hpos' : 0 < r' ^ 2 * t := by
          by_contra h0
          have : r' ^ 2 * t = 0 := by omega
          rw [this, mul_zero] at hc₁'
          omega
        have hlt' : r' ^ 2 * t < c₁ := by
          rw [hc₁']
          have hp2 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
          nlinarith
        have hw' : eisensteinNorm w' = (((r' ^ 2 * t) * c₂ : ℕ) : ℤ) := by
          rw [eisensteinNorm_mul, eisensteinNorm_natCast, hc₁'] at hw
          have hpz : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
          exact mul_left_cancel₀ hpz (by push_cast at hw ⊢; linear_combination hw)
        obtain ⟨z₁', z₂, hz₁', hz₂, hmul'⟩ :=
          ih (r' ^ 2 * t) hlt' w' c₂ r' t hpos' hc₂ rfl ht hw'
        refine ⟨(p : EisensteinInt) * z₁', z₂, ?_, hz₂, ?_⟩
        · rw [eisensteinNorm_mul, eisensteinNorm_natCast, hz₁', hc₁']
          push_cast; ring
        · rw [mul_assoc, hmul']
      · obtain ⟨π, hπ_norm, hπ_prime⟩ := exists_eisensteinNorm_eq_prime_of_mod_three_ne_two hp hp3
        have hpdvd_norm : (p : ℤ) ∣ eisensteinNorm w := by
          rw [hw]
          exact_mod_cast dvd_mul_of_dvd_left hpdvd c₂
        have hprod_p : (p : EisensteinInt) = π * star π := by
          have hcast : ((eisensteinNorm π : ℤ) : EisensteinInt) = π * star π := by
            rw [eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
            simp
          simpa [hπ_norm] using hcast
        have hpdvd_mul : (p : EisensteinInt) ∣ w * star w := by
          have hcast : ((eisensteinNorm w : ℤ) : EisensteinInt) = w * star w := by
            rw [eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
            simp
          rw [← hcast]
          obtain ⟨k, hk⟩ := hpdvd_norm
          refine ⟨(k : EisensteinInt), ?_⟩
          exact_mod_cast hk
        have hπdvd_mul : π ∣ w * star w := dvd_trans ⟨star π, hprod_p⟩ hpdvd_mul
        have hpeel : ∃ q : EisensteinInt, eisensteinNorm q = p ∧ q ∣ w := by
          rcases hπ_prime.dvd_or_dvd hπdvd_mul with h | h
          · exact ⟨π, hπ_norm, h⟩
          · obtain ⟨u, hu⟩ := h
            refine ⟨star π, by simpa using hπ_norm, star u, ?_⟩
            have hu' := congrArg star hu
            simpa [star_mul, mul_comm] using hu'
        obtain ⟨q, hq_norm, w', rfl⟩ := hpeel
        obtain ⟨r', t', hc₁', ht'⟩ := dvd_sq_mul_peel hfact ht hp hpdvd hp3
        have hc₁_div_pos : 0 < c₁ / p := Nat.div_pos (Nat.le_of_dvd hc₁ hpdvd) hp.pos
        have hc₁_div_lt : c₁ / p < c₁ := Nat.div_lt_self hc₁ hp.one_lt
        have hw' : eisensteinNorm w' = (((c₁ / p) * c₂ : ℕ) : ℤ) := by
          have hmul_div : p * (c₁ / p) = c₁ := Nat.mul_div_cancel' hpdvd
          rw [eisensteinNorm_mul, hq_norm] at hw
          have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          refine mul_left_cancel₀ hpz ?_
          calc (p : ℤ) * eisensteinNorm w' = ((c₁ * c₂ : ℕ) : ℤ) := hw
            _ = (((p * (c₁ / p)) * c₂ : ℕ) : ℤ) := by rw [hmul_div]
            _ = (p : ℤ) * (((c₁ / p) * c₂ : ℕ) : ℤ) := by push_cast; ring
        obtain ⟨z₁', z₂, hz₁', hz₂, hmul'⟩ :=
          ih (c₁ / p) hc₁_div_lt w' c₂ r' t' hc₁_div_pos hc₂ hc₁' ht' hw'
        refine ⟨q * z₁', z₂, ?_, hz₂, ?_⟩
        · rw [eisensteinNorm_mul, hq_norm, hz₁']
          exact_mod_cast Nat.mul_div_cancel' hpdvd
        · rw [mul_assoc, hmul']

/-- **Constructive norm-peeling theorem**: if $w \in \mathbb{Z}[\omega]$ has norm $c_1 c_2$ with
$c_1 = r^2 t > 0$, $c_2 > 0$, and no prime $p \equiv 2 \pmod{3}$ dividing $t$, then there exist
$z_1, z_2 \in \mathbb{Z}[\omega]$ such that $N(z_1) = c_1$, $N(z_2) = c_2$, and
$\overline{z_1} z_2 = w$. -/
theorem exists_factor_of_eisensteinNorm_eq_mul {w : EisensteinInt} {c₁ c₂ r t : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hfact : c₁ = r ^ 2 * t)
    (ht : ∀ p : ℕ, p.Prime → p ∣ t → p % 3 ≠ 2)
    (hw : eisensteinNorm w = ((c₁ * c₂ : ℕ) : ℤ)) :
    ∃ z₁ z₂ : EisensteinInt,
      eisensteinNorm z₁ = c₁ ∧ eisensteinNorm z₂ = c₂ ∧ star z₁ * z₂ = w := by
  obtain ⟨z₁', z₂, hz₁', hz₂, hmul⟩ :=
    exists_mul_factor_of_eisensteinNorm_eq_mul_aux c₁ w c₂ r t hc₁ hc₂ hfact ht hw
  exact ⟨star z₁', z₂, by simpa using hz₁', hz₂, by simpa using hmul⟩

end PrimeSplitting

end PaperLib.EisensteinInt
