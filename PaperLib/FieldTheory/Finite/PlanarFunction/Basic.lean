module

public import PaperLib.FieldTheory.Finite.PlanarFunction.DicksonMatrix

/-!
# Planar Functions, Dembowski–Ostrom Linearization, and Dickson Planarity

This module develops the foundational theory of planar (perfect nonlinear) functions and
polynomials over additive groups, commutative rings, and finite fields, together with the
Dembowski–Ostrom linearization reduction to Dickson's determinant criterion:

1. **Planar functions on additive commutative groups (`PaperLib.Function.IsPlanar`)**:
   a function $f : E \to E$ is planar when every nonzero directional difference
   $x \mapsto f(x + \varepsilon) - f(x)$ ($\varepsilon \neq 0$) is a bijection $E \to E$. We
   establish the zero-normalized difference characterization
   (`PaperLib.Function.isPlanar_iff_sub_const_bijective`), invariance under additive constants,
   additive homomorphisms, and unit scaling (`PaperLib.Function.IsPlanar.add_const`,
   `PaperLib.Function.IsPlanar.add_hom`, `PaperLib.Function.IsPlanar.smul_unit`,
   `PaperLib.Function.IsPlanar.mul_left_of_isUnit`), finite-domain injectivity/surjectivity
   equivalences, and the exponent-$2$ obstruction
   (`PaperLib.Function.not_isPlanar_of_two_nsmul_eq_zero`).
2. **Planar polynomials and Dembowski–Ostrom difference linearization
   (`PaperLib.Polynomial.IsPlanar`)**:
   a polynomial $f \in E[X]$ over a commutative ring $E$ is planar when $f(X + \varepsilon) - f(X)$
   is a permutation polynomial for every $\varepsilon \neq 0$, equivalently when evaluation
   $x \mapsto f(x)$ is a planar function (`PaperLib.Polynomial.isPlanar_iff_function`). Over
   associative and commutative $F$-algebras for a finite field $F$ of cardinality $q = |F|$, we
   establish the Frobenius polynomial identity $(X + \varepsilon)^{q^i} = X^{q^i} +
   \varepsilon^{q^i}$
   (`PaperLib.Polynomial.X_add_C_pow_natCard_pow`), the Dembowski–Ostrom monomial difference formula
   (`PaperLib.Polynomial.X_add_C_pow_add_sub_X_pow_sub_C`,
   `PaperLib.Polynomial.X_add_C_pow_two_mul_sub_X_pow_sub_C`), and the general $q$-linearization of
   Dembowski–Ostrom polynomial differences (`PaperLib.Polynomial.dembowskiOstrom_comp_X_add_C_sub`).
3. **Finite-field obstructions, Dickson reduction, and concrete witnesses**:
   nonexistence of planar functions and polynomials in characteristic $2$
   (`PaperLib.FiniteField.not_isPlanar_of_char_two`,
   `PaperLib.FiniteField.not_polynomial_isPlanar_of_char_two`), Dickson's determinant criterion for
   planar polynomials with $q$-linearized differences
   (`PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq`,
   `PaperLib.FiniteField.isPlanar_dembowskiOstrom_iff_det_dicksonMatrix_ne_zero`), planarity of
   $X^2$ and general quadratics in odd characteristic
   (`PaperLib.FiniteField.isPlanar_X_sq_of_two_ne_zero`,
   `PaperLib.FiniteField.isPlanar_X_sq_of_odd_card`), and concrete witnesses over `GaloisField 3 3`
   ($X^2$ and the non-permutation planar polynomial $X^4$) and `GaloisField 2 2` / `GaloisField 2 3`
   ($X^2$ and $X^3$).

## Main definitions

* `PaperLib.Function.IsPlanar`: predicate asserting that all nonzero directional differences
  $x \mapsto f(x + \varepsilon) - f(x)$ of $f : E \to E$ are bijective.
* `PaperLib.Polynomial.IsPlanar`: predicate asserting that all nonzero directional differences
  $f(X + \varepsilon) - f(X)$ of $f \in E[X]$ are permutation polynomials of $E$.

## Main results

* `PaperLib.Function.isPlanar_def`, `PaperLib.Function.isPlanar_iff`,
  `PaperLib.Function.IsPlanar.bijective`, `PaperLib.Function.IsPlanar.existsUnique`,
  `PaperLib.Function.isPlanar_iff_sub_const_bijective`: planar functions and zero-normalized
  differences.
* `PaperLib.Function.isPlanar_add_hom_iff`, `PaperLib.Function.IsPlanar.add_hom`,
  `PaperLib.Function.isPlanar_add_const_iff`, `PaperLib.Function.IsPlanar.add_const`,
  `PaperLib.Function.isPlanar_smul_unit_iff`, `PaperLib.Function.IsPlanar.smul_unit`,
  `PaperLib.Function.isPlanar_smul_of_isUnit_iff`, `PaperLib.Function.IsPlanar.smul_of_isUnit`,
  `PaperLib.Function.isPlanar_mul_left_of_isUnit_iff`,
  `PaperLib.Function.IsPlanar.mul_left_of_isUnit`, `PaperLib.Function.isPlanar_iff_injective`,
  `PaperLib.Function.isPlanar_iff_surjective`,
  `PaperLib.Function.not_isPlanar_of_two_nsmul_eq_zero`,
  `PaperLib.Function.not_isPlanar_of_add_self_eq_zero`: invariance, finite criteria, and the
  exponent-$2$ obstruction for planar functions.
* `PaperLib.Polynomial.isPlanar_def`, `PaperLib.Polynomial.isPlanar_iff`,
  `PaperLib.Polynomial.isPlanar_iff_function`, `PaperLib.Polynomial.isPlanar_iff_sub_eval`,
  `PaperLib.Polynomial.isPlanar_C_mul_of_isUnit_iff`,
  `PaperLib.Polynomial.IsPlanar.C_mul_of_isUnit`,
  `PaperLib.Polynomial.isPlanar_add_C_iff`, `PaperLib.Polynomial.IsPlanar.add_C`,
  `PaperLib.Polynomial.isPlanar_add_C_mul_X_iff`, `PaperLib.Polynomial.IsPlanar.add_C_mul_X`,
  `PaperLib.Polynomial.isPlanar_iff_injective_diff`,
  `PaperLib.Polynomial.isPlanar_iff_surjective_diff`: planar polynomials, invariance laws, and
  finite-ring criteria.
* `PaperLib.Polynomial.X_add_C_pow_natCard_pow`,
  `PaperLib.Polynomial.X_add_C_pow_add_sub_X_pow_sub_C`,
  `PaperLib.Polynomial.X_add_C_pow_two_mul_sub_X_pow_sub_C`,
  `PaperLib.Polynomial.dembowskiOstrom_comp_X_add_C_sub`,
  `PaperLib.Polynomial.isQLinearized_dembowskiOstrom_diff`: Frobenius polynomial identity and
  Dembowski–Ostrom difference linearization.
* `PaperLib.FiniteField.not_isPlanar_of_char_two`,
  `PaperLib.FiniteField.not_polynomial_isPlanar_of_char_two`,
  `PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_eval_diff_eq`,
  `PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq`,
  `PaperLib.FiniteField.isPlanar_dembowskiOstrom_iff_det_dicksonMatrix_ne_zero`,
  `PaperLib.FiniteField.isPlanar_X_sq_of_two_ne_zero`,
  `PaperLib.FiniteField.isPlanar_quadratic_of_two_ne_zero`,
  `PaperLib.FiniteField.isPlanar_X_sq_of_odd_card`: characteristic-$2$ obstruction, Dickson
  determinant reduction, quadratic planarity, and concrete witnesses over `GaloisField 3 3`,
  `GaloisField 2 2`, and `GaloisField 2 3`.

## References

* P. Dembowski and T. G. Ostrom, *Planes of order n with collineation groups of order n²*,
  Mathematische Zeitschrift (1968), doi:10.1007/bf01111042.
* R. S. Coulter and R. W. Matthews, *Planar Functions and Planes of Lenz-Barlotti Class II*,
  Designs, Codes and Cryptography (1997), doi:10.1023/a:1008292303803.
* G. L. Mullen and D. Panario, *Handbook of Finite Fields*, Chapman & Hall/CRC, Boca Raton, FL,
  2013, doi:10.1201/b15006.
* João Paulo Guardieiro, Adler Marques, Luciane Quoos, Guilherme Tizziotti, *On planar functions
  over $\mathbb{F}_{q^3}$*, arXiv:2605.26263 (2026) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

/-! ### 1. Planar Functions on Additive Commutative Groups -/

namespace Function

open _root_.Function

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- A function $f : E \to E$ on an additive commutative group is *planar* (or *perfect nonlinear*)
if for every nonzero $\varepsilon \in E$, the directional difference map
$x \mapsto f(x + \varepsilon) - f(x)$ is a bijection $E \to E$. -/
def IsPlanar (f : E → E) : Prop :=
  ∀ ε : E, ε ≠ 0 → Bijective (fun x : E ↦ f (x + ε) - f x)

/-- Definitional unfolding of `PaperLib.Function.IsPlanar`. -/
theorem isPlanar_def (f : E → E) :
    IsPlanar f = ∀ ε : E, ε ≠ 0 → Bijective (fun x : E ↦ f (x + ε) - f x) := by
  rfl

/-- Equivalence characterization of `PaperLib.Function.IsPlanar`. -/
@[grind =]
theorem isPlanar_iff {f : E → E} :
    IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → Bijective (fun x : E ↦ f (x + ε) - f x) := by
  exact Iff.rfl

/-- For a planar function $f : E \to E$ and any nonzero $\varepsilon \in E$, the directional
difference map $x \mapsto f(x + \varepsilon) - f(x)$ is bijective. -/
theorem IsPlanar.bijective {f : E → E} (hf : IsPlanar f) {ε : E} (hε : ε ≠ 0) :
    Bijective (fun x : E ↦ f (x + ε) - f x) :=
  hf ε hε

/-- For a planar function $f : E \to E$, every nonzero $\varepsilon \in E$, and every $y \in E$,
there exists a unique $x \in E$ satisfying $f(x + \varepsilon) - f(x) = y$. -/
theorem IsPlanar.existsUnique {f : E → E} (hf : IsPlanar f) {ε : E} (hε : ε ≠ 0) (y : E) :
    ∃! x : E, f (x + ε) - f x = y :=
  (hf.bijective hε).existsUnique y

/-- A function $f : E \to E$ is planar if and only if for every nonzero $\varepsilon \in E$, the
zero-normalized difference map $x \mapsto f(x + \varepsilon) - f(x) - f(\varepsilon)$ is a
bijection $E \to E$. -/
theorem isPlanar_iff_sub_const_bijective (f : E → E) :
    IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → Bijective (fun x : E ↦ f (x + ε) - f x - f ε) := by
  refine forall₂_congr fun ε _ ↦ ?_
  have hfn : (fun x : E ↦ f (x + ε) - f x - f ε) =
      Equiv.subRight (f ε) ∘ fun x : E ↦ f (x + ε) - f x :=
    rfl
  rw [hfn]
  exact ((Equiv.subRight (f ε)).bijective.of_comp_iff' _).symm

/-- Adding an additive group homomorphism $h : E \to+ E$ preserves planarity of $f : E \to E$. -/
theorem isPlanar_add_hom_iff (f : E → E) (h : E →+ E) :
    IsPlanar (fun x : E ↦ f x + h x) ↔ IsPlanar f := by
  rw [isPlanar_iff, isPlanar_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hfn : (fun x : E ↦ (f (x + ε) + h (x + ε)) - (f x + h x)) =
      Equiv.addRight (h ε) ∘ fun x : E ↦ f (x + ε) - f x := by
    ext x
    change f (x + ε) + h (x + ε) - (f x + h x) = f (x + ε) - f x + h ε
    rw [map_add]
    abel
  rw [hfn]
  exact (Equiv.addRight (h ε)).bijective.of_comp_iff' _

/-- Adding an additive group homomorphism $h : E \to+ E$ to a planar function produces a planar
function. -/
theorem IsPlanar.add_hom {f : E → E} (hf : IsPlanar f) (h : E →+ E) :
    IsPlanar (fun x : E ↦ f x + h x) :=
  (isPlanar_add_hom_iff f h).mpr hf

/-- Adding a constant $c \in E$ preserves planarity of $f : E \to E$. -/
theorem isPlanar_add_const_iff (f : E → E) (c : E) :
    IsPlanar (fun x : E ↦ f x + c) ↔ IsPlanar f := by
  refine forall₂_congr fun ε _ ↦ ?_
  have hfn : (fun x : E ↦ (f (x + ε) + c) - (f x + c)) = fun x : E ↦ f (x + ε) - f x := by
    ext x
    abel
  rw [hfn]

/-- Adding a constant $c \in E$ to a planar function produces a planar function. -/
theorem IsPlanar.add_const {f : E → E} (hf : IsPlanar f) (c : E) :
    IsPlanar (fun x : E ↦ f x + c) :=
  (isPlanar_add_const_iff f c).mpr hf

/-- Scaling by a unit $u \in R^\times$ of a monoid $R$ with a distributive action on $E$ preserves
planarity. -/
theorem isPlanar_smul_unit_iff {R : Type*} [Monoid R] [DistribMulAction R E]
    (u : Rˣ) (f : E → E) :
    IsPlanar (fun x : E ↦ u • f x) ↔ IsPlanar f := by
  refine forall₂_congr fun ε _ ↦ ?_
  let e : E ≃ E :=
    { toFun := fun y ↦ u • y
      invFun := fun y ↦ u⁻¹ • y
      left_inv := fun y ↦ by simp [Units.smul_def, ← mul_smul]
      right_inv := fun y ↦ by simp [Units.smul_def, ← mul_smul] }
  have hfn : (fun x : E ↦ u • f (x + ε) - u • f x) = e ∘ fun x : E ↦ f (x + ε) - f x := by
    ext x
    simp [e, Units.smul_def, smul_sub]
  rw [hfn]
  exact e.bijective.of_comp_iff' _

/-- Scaling a planar function by a unit $u \in R^\times$ of a monoid $R$ with a distributive
action on $E$ produces a planar function. -/
theorem IsPlanar.smul_unit {R : Type*} [Monoid R] [DistribMulAction R E]
    {f : E → E} (hf : IsPlanar f) (u : Rˣ) :
    IsPlanar (fun x : E ↦ u • f x) :=
  (isPlanar_smul_unit_iff u f).mpr hf

/-- Scaling by a unit element $c \in R$ (`IsUnit c`) of a monoid $R$ with a distributive action on
$E$ preserves planarity. -/
theorem isPlanar_smul_of_isUnit_iff {R : Type*} [Monoid R] [DistribMulAction R E]
    {c : R} (hc : IsUnit c) (f : E → E) :
    IsPlanar (fun x : E ↦ c • f x) ↔ IsPlanar f := by
  rcases hc with ⟨u, rfl⟩
  exact isPlanar_smul_unit_iff u f

/-- Scaling a planar function by a unit element $c \in R$ (`IsUnit c`) produces a planar function.
-/
theorem IsPlanar.smul_of_isUnit {R : Type*} [Monoid R] [DistribMulAction R E]
    {f : E → E} (hf : IsPlanar f) {c : R} (hc : IsUnit c) :
    IsPlanar (fun x : E ↦ c • f x) :=
  (isPlanar_smul_of_isUnit_iff hc f).mpr hf

/-- Over a finite additive commutative group $E$, $f : E \to E$ is planar iff every nonzero
directional difference map $x \mapsto f(x + \varepsilon) - f(x)$ is injective. -/
theorem isPlanar_iff_injective [Finite E] {f : E → E} :
    IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → Injective (fun x : E ↦ f (x + ε) - f x) :=
  forall₂_congr fun _ _ ↦ Finite.injective_iff_bijective.symm

/-- Over a finite additive commutative group $E$, $f : E \to E$ is planar iff every nonzero
directional difference map $x \mapsto f(x + \varepsilon) - f(x)$ is surjective. -/
theorem isPlanar_iff_surjective [Finite E] {f : E → E} :
    IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → Surjective (fun x : E ↦ f (x + ε) - f x) :=
  forall₂_congr fun _ _ ↦ Finite.surjective_iff_bijective.symm

/-- Over any nontrivial additive commutative group $E$ of exponent $2$ (`∀ x : E, 2 • x = 0`), no
function $f : E \to E$ is planar. -/
theorem not_isPlanar_of_two_nsmul_eq_zero [Nontrivial E] (h2 : ∀ x : E, 2 • x = 0)
    (f : E → E) : ¬ IsPlanar f := by
  intro hf
  obtain ⟨ε, hε⟩ := exists_ne (0 : E)
  have hadd : ∀ x : E, x + x = 0 := fun x ↦ by simpa [two_nsmul] using h2 x
  have hneg : ∀ x : E, -x = x := fun x ↦ neg_eq_iff_add_eq_zero.mpr (hadd x)
  have heq : f (0 + ε) - f 0 = f (ε + ε) - f ε := by
    rw [zero_add, hadd ε, sub_eq_add_neg, sub_eq_add_neg, hneg (f 0), hneg (f ε), add_comm]
  exact hε ((hf.bijective hε).injective heq).symm

/-- Over any nontrivial additive commutative group $E$ satisfying `∀ x : E, x + x = 0`, no
function $f : E \to E$ is planar. -/
theorem not_isPlanar_of_add_self_eq_zero [Nontrivial E] (h2 : ∀ x : E, x + x = 0)
    (f : E → E) : ¬ IsPlanar f :=
  not_isPlanar_of_two_nsmul_eq_zero (fun x ↦ by simpa [two_nsmul] using h2 x) f

end AddCommGroup

section Ring

/-- Left multiplication by a unit element $c \in E$ (`IsUnit c`) of a ring $E$ preserves
planarity. -/
theorem isPlanar_mul_left_of_isUnit_iff {E : Type*} [Ring E] {c : E} (hc : IsUnit c)
    (f : E → E) :
    IsPlanar (fun x : E ↦ c * f x) ↔ IsPlanar f := by
  simpa [smul_eq_mul] using isPlanar_smul_of_isUnit_iff hc f

/-- Left multiplication of a planar function by a unit element $c \in E$ (`IsUnit c`) of a ring
$E$ produces a planar function. -/
theorem IsPlanar.mul_left_of_isUnit {E : Type*} [Ring E] {f : E → E} (hf : IsPlanar f)
    {c : E} (hc : IsUnit c) :
    IsPlanar (fun x : E ↦ c * f x) :=
  (isPlanar_mul_left_of_isUnit_iff hc f).mpr hf

end Ring

end Function

/-! ### 2. Planar Polynomials and Dembowski–Ostrom Linearization -/

namespace Polynomial

open _root_.Polynomial
open scoped _root_.Polynomial

section CommRing

variable {E : Type*} [CommRing E]

/-- A polynomial $f \in E[X]$ over a commutative ring $E$ is a *planar polynomial* over $E$ if
for every nonzero $\varepsilon \in E$, the difference polynomial $f(X + \varepsilon) - f(X)$ is a
permutation polynomial of $E$. -/
def IsPlanar (f : E[X]) : Prop :=
  ∀ ε : E, ε ≠ 0 → (f.comp (X + C ε) - f).IsPermutation

/-- Definitional unfolding of `PaperLib.Polynomial.IsPlanar`. -/
theorem isPlanar_def (f : E[X]) :
    IsPlanar f = ∀ ε : E, ε ≠ 0 → (f.comp (X + C ε) - f).IsPermutation := by
  rfl

/-- Equivalence characterization of `PaperLib.Polynomial.IsPlanar`. -/
@[grind =]
theorem isPlanar_iff {f : E[X]} :
    IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → (f.comp (X + C ε) - f).IsPermutation := by
  exact Iff.rfl

/-- A polynomial $f \in E[X]$ over a commutative ring $E$ is planar if and only if its evaluation
map $x \mapsto f(x)$ is a planar function on $(E, +)$. -/
theorem isPlanar_iff_function {f : E[X]} :
    IsPlanar f ↔ Function.IsPlanar (fun x : E ↦ f.eval x) := by
  refine forall₂_congr fun ε _ ↦ ?_
  rw [isPermutation_iff]
  have hfn : (fun x : E ↦ (f.comp (X + C ε) - f).eval x) =
      fun x : E ↦ f.eval (x + ε) - f.eval x := by
    ext x
    simp [eval_comp]
  rw [hfn]

/-- A polynomial $f \in E[X]$ is planar over $E$ if and only if for every nonzero
$\varepsilon \in E$, the zero-normalized difference polynomial
$f(X + \varepsilon) - f(X) - f(\varepsilon)$ is a permutation polynomial of $E$. -/
theorem isPlanar_iff_sub_eval {f : E[X]} :
    IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → (f.comp (X + C ε) - f - C (f.eval ε)).IsPermutation := by
  rw [isPlanar_iff_function, Function.isPlanar_iff_sub_const_bijective]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [isPermutation_iff]
  have hfn : (fun x : E ↦ (f.comp (X + C ε) - f - C (f.eval ε)).eval x) =
      fun x : E ↦ f.eval (x + ε) - f.eval x - f.eval ε := by
    ext x
    simp [eval_comp]
  rw [hfn]

/-- Multiplying a polynomial $f \in E[X]$ on the left by a unit constant `C c` preserves
planarity. -/
theorem isPlanar_C_mul_of_isUnit_iff {f : E[X]} {c : E} (hc : IsUnit c) :
    IsPlanar (C c * f) ↔ IsPlanar f := by
  rw [isPlanar_iff_function, isPlanar_iff_function]
  simpa [eval_mul, eval_C] using Function.isPlanar_mul_left_of_isUnit_iff hc (fun x : E ↦ f.eval x)

/-- Multiplying a planar polynomial $f \in E[X]$ on the left by a unit constant `C c` produces a
planar polynomial. -/
theorem IsPlanar.C_mul_of_isUnit {f : E[X]} (hf : IsPlanar f) {c : E} (hc : IsUnit c) :
    IsPlanar (C c * f) :=
  (isPlanar_C_mul_of_isUnit_iff hc).mpr hf

/-- Adding a constant polynomial `C c` preserves planarity of $f \in E[X]$. -/
theorem isPlanar_add_C_iff (f : E[X]) (c : E) :
    IsPlanar (f + C c) ↔ IsPlanar f := by
  rw [isPlanar_iff_function, isPlanar_iff_function]
  simpa [eval_add, eval_C] using Function.isPlanar_add_const_iff (fun x : E ↦ f.eval x) c

/-- Adding a constant polynomial `C c` to a planar polynomial produces a planar polynomial. -/
theorem IsPlanar.add_C {f : E[X]} (hf : IsPlanar f) (c : E) :
    IsPlanar (f + C c) :=
  (isPlanar_add_C_iff f c).mpr hf

/-- Adding a linear polynomial `C b * X` preserves planarity of $f \in E[X]$. -/
theorem isPlanar_add_C_mul_X_iff (f : E[X]) (b : E) :
    IsPlanar (f + C b * X) ↔ IsPlanar f := by
  rw [isPlanar_iff_function, isPlanar_iff_function]
  simpa [eval_add, eval_mul, eval_C, eval_X] using
    Function.isPlanar_add_hom_iff (fun x : E ↦ f.eval x) (AddMonoidHom.mulLeft b)

/-- Adding a linear polynomial `C b * X` to a planar polynomial produces a planar polynomial. -/
theorem IsPlanar.add_C_mul_X {f : E[X]} (hf : IsPlanar f) (b : E) :
    IsPlanar (f + C b * X) :=
  (isPlanar_add_C_mul_X_iff f b).mpr hf

/-- Over a finite commutative ring $E$, $f \in E[X]$ is planar if and only if for every nonzero
$\varepsilon \in E$, the evaluation map of $f(X + \varepsilon) - f(X)$ is injective on $E$. -/
theorem isPlanar_iff_injective_diff [Finite E] {f : E[X]} :
    IsPlanar f ↔
      ∀ ε : E, ε ≠ 0 → _root_.Function.Injective (fun x : E ↦ (f.comp (X + C ε) - f).eval x) :=
  forall₂_congr fun _ _ ↦ isPermutation_iff_injective

/-- Over a finite commutative ring $E$, $f \in E[X]$ is planar if and only if for every nonzero
$\varepsilon \in E$, the evaluation map of $f(X + \varepsilon) - f(X)$ is surjective on $E$. -/
theorem isPlanar_iff_surjective_diff [Finite E] {f : E[X]} :
    IsPlanar f ↔
      ∀ ε : E, ε ≠ 0 →
        _root_.Function.Surjective (fun x : E ↦ (f.comp (X + C ε) - f).eval x) :=
  forall₂_congr fun _ _ ↦ isPermutation_iff_surjective

end CommRing

section DembowskiOstrom

/-- **Frobenius polynomial identity**: over any associative $F$-algebra $E$ for a finite field $F$
of cardinality $q = |F|$, $(X + \varepsilon)^{q^i} = X^{q^i} + \varepsilon^{q^i}$ in $E[X]$ for
every $i \in \mathbb{N}$. -/
theorem X_add_C_pow_natCard_pow {F E : Type*} [Field F] [Finite F] [Semiring E] [Algebra F E]
    (ε : E) (i : ℕ) :
    (X + C ε : E[X]) ^ (Nat.card F ^ i) = X ^ (Nat.card F ^ i) + C (ε ^ (Nat.card F ^ i)) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact Subsingleton.elim _ _
  · let _ := Fintype.ofFinite F
    obtain ⟨p, hcharF, r, hp, hcard⟩ := _root_.FiniteField.card' F
    have : Fact p.Prime := ⟨hp⟩
    have : CharP E p := (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective p).mp hcharF
    have hpow : Nat.card F ^ i = p ^ (r * i) := by
      rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
    rw [hpow, add_pow_char_pow_of_commute _ _ (commute_X (C ε)), ← C_pow]

/-- **Dembowski–Ostrom monomial difference identity**: over any unital associative $F$-algebra $E$
for a finite field $F$ of cardinality $q = |F|$,
$(X + \varepsilon)^{q^i + q^j} - X^{q^i + q^j} - \varepsilon^{q^i + q^j} =
\varepsilon^{q^j} X^{q^i} + \varepsilon^{q^i} X^{q^j}$
in $E[X]$ for all $i, j \in \mathbb{N}$. -/
theorem X_add_C_pow_add_sub_X_pow_sub_C {F E : Type*} [Field F] [Finite F] [Ring E] [Algebra F E]
    (ε : E) (i j : ℕ) :
    (X + C ε : E[X]) ^ (Nat.card F ^ i + Nat.card F ^ j) -
        X ^ (Nat.card F ^ i + Nat.card F ^ j) -
        C (ε ^ (Nat.card F ^ i + Nat.card F ^ j)) =
      C (ε ^ (Nat.card F ^ j)) * X ^ (Nat.card F ^ i) +
        C (ε ^ (Nat.card F ^ i)) * X ^ (Nat.card F ^ j) := by
  have hi := X_add_C_pow_natCard_pow (F := F) ε i
  have hj := X_add_C_pow_natCard_pow (F := F) ε j
  have hcomm : X ^ (Nat.card F ^ i) * C (ε ^ (Nat.card F ^ j)) =
      C (ε ^ (Nat.card F ^ j)) * X ^ (Nat.card F ^ i) :=
    ((commute_X (C (ε ^ (Nat.card F ^ j)))).pow_left (Nat.card F ^ i)).eq
  rw [pow_add, hi, hj, add_mul, mul_add, mul_add, ← pow_add, hcomm, ← map_mul, ← pow_add]
  abel

/-- Diagonal ($i = j$) Dembowski–Ostrom difference identity:
$(X + \varepsilon)^{2 q^i} - X^{2 q^i} - \varepsilon^{2 q^i} = 2 \varepsilon^{q^i} X^{q^i}$ in
$E[X]$. -/
theorem X_add_C_pow_two_mul_sub_X_pow_sub_C {F E : Type*} [Field F] [Finite F] [Ring E]
    [Algebra F E] (ε : E) (i : ℕ) :
    (X + C ε : E[X]) ^ (2 * Nat.card F ^ i) - X ^ (2 * Nat.card F ^ i) -
        C (ε ^ (2 * Nat.card F ^ i)) =
      C (2 * ε ^ (Nat.card F ^ i)) * X ^ (Nat.card F ^ i) := by
  have htwo : 2 * Nat.card F ^ i = Nat.card F ^ i + Nat.card F ^ i := two_mul _
  rw [htwo, X_add_C_pow_add_sub_X_pow_sub_C (F := F) ε i i]
  simp only [two_mul, map_add, add_mul]

/-- **Dembowski–Ostrom linearization identity**: over any commutative $F$-algebra $E$ for a finite
field $F$ of cardinality $q = |F|$, the zero-normalized difference $f(X + \varepsilon) - f(X) -
f(\varepsilon)$ of a $q$-Dembowski–Ostrom polynomial
$\sum_{0 \le i \le j < n} a_{i, j} X^{q^i + q^j} \in E[X]$ equals
`PaperLib.Polynomial.qLinearizedFin q c` with coefficients
$c_i = 2 a_{i, i} \varepsilon^{q^i} + \sum_{i < j} a_{i, j} \varepsilon^{q^j} +
\sum_{j < i} a_{j, i} \varepsilon^{q^j}$. -/
theorem dembowskiOstrom_comp_X_add_C_sub {F E : Type*} [Field F] [Finite F] [CommRing E]
    [Algebra F E] (n : ℕ) (a : Fin n → Fin n → E) (ε : E) :
    let f : E[X] := ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
      C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ))
    f.comp (X + C ε) - f - C (f.eval ε) =
      qLinearizedFin (Nat.card F) (fun i : Fin n ↦
        2 * a i i * ε ^ (Nat.card F ^ (i : ℕ)) +
          ∑ j ∈ Finset.Ioi i, a i j * ε ^ (Nat.card F ^ (j : ℕ)) +
          ∑ j ∈ Finset.Iio i, a j i * ε ^ (Nat.card F ^ (j : ℕ))) := by
  classical
  intro f
  have hterm : ∀ i j : Fin n,
      (C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ))).comp (X + C ε) -
        C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ)) -
        C ((C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ))).eval ε) =
      C (a i j * ε ^ (Nat.card F ^ (j : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) +
        C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ)) := by
    intro i j
    simp only [mul_comp, C_comp, pow_comp, X_comp, eval_mul, eval_C, eval_pow, eval_X, map_mul]
    rw [show C (a i j) * (X + C ε) ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ)) -
          C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ)) -
          C (a i j) * C (ε ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ))) =
        C (a i j) * ((X + C ε) ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ)) -
          X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ)) -
          C (ε ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ)))) by ring,
      X_add_C_pow_add_sub_X_pow_sub_C (F := F)]
    ring
  have hf_exp : f.comp (X + C ε) - f - C (f.eval ε) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (C (a i j * ε ^ (Nat.card F ^ (j : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) +
          C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ))) := by
    simp only [f, sum_comp, eval_finsetSum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact hterm i j
  have hsplit : ∀ i : Fin n,
      (∑ j ∈ Finset.Ici i,
        (C (a i j * ε ^ (Nat.card F ^ (j : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) +
          C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ)))) =
      C (2 * a i i * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) +
        (∑ j ∈ Finset.Ioi i,
          C (a i j * ε ^ (Nat.card F ^ (j : ℕ))) * X ^ (Nat.card F ^ (i : ℕ))) +
        (∑ j ∈ Finset.Ioi i,
          C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ))) := by
    intro i
    have hIci : Finset.Ici i = insert i (Finset.Ioi i) := by
      ext j
      simp [le_iff_eq_or_lt]
    have hdiag : C (a i i * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) +
        C (a i i * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) =
        C (2 * a i i * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (i : ℕ)) := by
      simp only [map_mul, map_ofNat]
      ring
    rw [hIci, Finset.sum_insert Finset.notMem_Ioi_self, Finset.sum_add_distrib, hdiag,
      ← add_assoc]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ))) =
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j,
        C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ)) := by
    have hL : ∀ i : Fin n,
        (∑ j ∈ Finset.Ioi i,
            C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ))) =
          ∑ j : Fin n, if i < j then
            C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ)) else 0 :=
      fun i ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have hR : ∀ j : Fin n,
        (∑ i ∈ Finset.Iio j,
            C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ))) =
          ∑ i : Fin n, if i < j then
            C (a i j * ε ^ (Nat.card F ^ (i : ℕ))) * X ^ (Nat.card F ^ (j : ℕ)) else 0 :=
      fun j ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    simp_rw [hL, hR]
    exact Finset.sum_comm
  rw [hf_exp]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, qLinearizedFin_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← Finset.sum_mul, ← map_sum, ← map_add, ← add_mul]

/-- The zero-normalized difference $f(X + \varepsilon) - f(X) - f(\varepsilon)$ of a
$q$-Dembowski–Ostrom polynomial over a commutative $F$-algebra is $q$-linearized. -/
theorem isQLinearized_dembowskiOstrom_diff {F E : Type*} [Field F] [Finite F] [CommRing E]
    [Algebra F E] (n : ℕ) (a : Fin n → Fin n → E) (ε : E) :
    let f : E[X] := ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
      C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ))
    (f.comp (X + C ε) - f - C (f.eval ε)).IsQLinearized (Nat.card F) := by
  intro f
  rw [dembowskiOstrom_comp_X_add_C_sub]
  exact isQLinearized_qLinearizedFin (Nat.card F) _

end DembowskiOstrom

end Polynomial

/-! ### 3. Finite-Field Characteristic Obstructions, Dickson Criterion, and Witnesses -/

namespace FiniteField

open _root_.FiniteField
open _root_.Polynomial
open scoped _root_.Polynomial

section CharTwo

private lemma nontrivial_of_charP_two {E : Type*} [Ring E] [CharP E 2] : Nontrivial E := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h1 : ((1 : ℕ) : E) = 0 := by simpa using h.symm
  rw [CharP.cast_eq_zero_iff E 2] at h1
  omega

/-- Over any ring $E$ of characteristic $2$ (in particular, any field of characteristic $2$), no
function $f : E \to E$ is planar. -/
theorem not_isPlanar_of_char_two {E : Type*} [Ring E] [CharP E 2] (f : E → E) :
    ¬ Function.IsPlanar f := by
  have : Nontrivial E := nontrivial_of_charP_two
  exact Function.not_isPlanar_of_add_self_eq_zero CharTwo.add_self_eq_zero f

/-- Over any commutative ring $E$ of characteristic $2$ (in particular, any field of characteristic
$2$), no polynomial $f \in E[X]$ is planar. -/
theorem not_polynomial_isPlanar_of_char_two {E : Type*} [CommRing E] [CharP E 2] (f : E[X]) :
    ¬ Polynomial.IsPlanar f := by
  rw [Polynomial.isPlanar_iff_function]
  exact not_isPlanar_of_char_two _

end CharTwo

section DicksonPlanarity

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- **Dickson reduction for planar polynomials (evaluation form)**: over a degree-$n$ finite field
extension $E / F$ with $q = |F|$, if for every nonzero $\varepsilon \in E$ the evaluation of
$f(X + \varepsilon) - f(X) - f(\varepsilon)$ agrees on $E$ with
`PaperLib.Polynomial.qLinearizedFin q (c ε)`, then $f$ is planar over $E$ if and only if
`det (PaperLib.FiniteField.dicksonMatrix q (c ε)) ≠ 0` for all $\varepsilon \neq 0$. -/
theorem isPlanar_iff_det_dicksonMatrix_ne_zero_of_eval_diff_eq {n : ℕ}
    (hn : Module.finrank F E = n) {f : E[X]} {c : E → Fin n → E}
    (hc : ∀ ε : E, ε ≠ 0 → ∀ x : E,
      (f.comp (X + C ε) - f - C (f.eval ε)).eval x =
        (Polynomial.qLinearizedFin (Nat.card F) (c ε)).eval x) :
    Polynomial.IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → (dicksonMatrix (Nat.card F) (c ε)).det ≠ 0 := by
  rw [Polynomial.isPlanar_iff_sub_eval]
  refine forall₂_congr fun ε hε ↦ ?_
  have hperm : (f.comp (X + C ε) - f - C (f.eval ε)).IsPermutation ↔
      (Polynomial.qLinearizedFin (Nat.card F) (c ε)).IsPermutation := by
    rw [_root_.Polynomial.isPermutation_iff, _root_.Polynomial.isPermutation_iff]
    have hfun : (fun x : E ↦ (f.comp (X + C ε) - f - C (f.eval ε)).eval x) =
        fun x : E ↦ (Polynomial.qLinearizedFin (Nat.card F) (c ε)).eval x :=
      funext (hc ε hε)
    rw [hfun]
  rw [hperm, isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero hn (c ε)]

/-- **Dickson reduction for planar polynomials (polynomial identity form)**: over a degree-$n$
finite field extension $E / F$ with $q = |F|$, if
$f(X + \varepsilon) - f(X) - f(\varepsilon) = L_{c(\varepsilon)}(X)$ in $E[X]$ for every nonzero
$\varepsilon \in E$, then $f$ is planar over $E$ if and only if
`det (PaperLib.FiniteField.dicksonMatrix q (c ε)) ≠ 0` for all $\varepsilon \neq 0$. -/
theorem isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq {n : ℕ}
    (hn : Module.finrank F E = n) {f : E[X]} {c : E → Fin n → E}
    (hc : ∀ ε : E, ε ≠ 0 →
      f.comp (X + C ε) - f - C (f.eval ε) = Polynomial.qLinearizedFin (Nat.card F) (c ε)) :
    Polynomial.IsPlanar f ↔ ∀ ε : E, ε ≠ 0 → (dicksonMatrix (Nat.card F) (c ε)).det ≠ 0 :=
  isPlanar_iff_det_dicksonMatrix_ne_zero_of_eval_diff_eq hn fun ε hε x ↦ by rw [hc ε hε]

/-- **Dickson determinant criterion for Dembowski–Ostrom polynomials**: over a degree-$n$ finite
field extension $E / F$ with $q = |F|$, a $q$-Dembowski–Ostrom polynomial
$f(X) = \sum_{0 \le i \le j < n} a_{i, j} X^{q^i + q^j} \in E[X]$ is planar over $E$ if and only
if `det (PaperLib.FiniteField.dicksonMatrix q (c ε)) ≠ 0` for every nonzero $\varepsilon \in E$,
where $c(\varepsilon)_i = 2 a_{i, i} \varepsilon^{q^i} + \sum_{i < j} a_{i, j} \varepsilon^{q^j} +
\sum_{j < i} a_{j, i} \varepsilon^{q^j}$. -/
theorem isPlanar_dembowskiOstrom_iff_det_dicksonMatrix_ne_zero {n : ℕ}
    (hn : Module.finrank F E = n) (a : Fin n → Fin n → E) :
    Polynomial.IsPlanar (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        C (a i j) * X ^ (Nat.card F ^ (i : ℕ) + Nat.card F ^ (j : ℕ))) ↔
      ∀ ε : E, ε ≠ 0 →
        (dicksonMatrix (Nat.card F) (fun i : Fin n ↦
          2 * a i i * ε ^ (Nat.card F ^ (i : ℕ)) +
            ∑ j ∈ Finset.Ioi i, a i j * ε ^ (Nat.card F ^ (j : ℕ)) +
            ∑ j ∈ Finset.Iio i, a j i * ε ^ (Nat.card F ^ (j : ℕ)))).det ≠ 0 :=
  isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq hn fun ε _ ↦
    Polynomial.dembowskiOstrom_comp_X_add_C_sub n a ε

end DicksonPlanarity

section Quadratic

/-- Over any field $E$ with `(2 : E) ≠ 0`, the quadratic monomial $X^2 \in E[X]$ is planar. -/
theorem isPlanar_X_sq_of_two_ne_zero {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) :
    Polynomial.IsPlanar (X ^ 2 : E[X]) := by
  rw [Polynomial.isPlanar_iff]
  intro ε hε
  have hdiff : (X ^ 2 : E[X]).comp (X + C ε) - X ^ 2 = C (2 * ε) * X + C (ε ^ 2) := by
    rw [X_pow_comp]
    simp only [map_mul, map_ofNat, map_pow]
    ring
  rw [hdiff]
  exact (IsUnit.mk0 (2 * ε) (mul_ne_zero h2 hε)).isPermutation_C_mul_X_add_C (ε ^ 2)

/-- Over any field $E$ with `(2 : E) ≠ 0`, every quadratic polynomial
$a X^2 + b X + c \in E[X]$ with $a \neq 0$ is planar. -/
theorem isPlanar_quadratic_of_two_ne_zero {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    {a : E} (ha : a ≠ 0) (b c : E) :
    Polynomial.IsPlanar (C a * X ^ 2 + C b * X + C c : E[X]) :=
  (((isPlanar_X_sq_of_two_ne_zero h2).C_mul_of_isUnit (IsUnit.mk0 a ha)).add_C_mul_X b).add_C c

/-- Over any finite field $E$ of odd cardinality, the quadratic monomial $X^2 \in E[X]$ is
planar. -/
theorem isPlanar_X_sq_of_odd_card {E : Type*} [Field E] [Finite E] (hodd : Odd (Nat.card E)) :
    Polynomial.IsPlanar (X ^ 2 : E[X]) := by
  refine isPlanar_X_sq_of_two_ne_zero fun h2 ↦ ?_
  let _ := Fintype.ofFinite E
  obtain ⟨p, hchar, n, hp, hcard⟩ := _root_.FiniteField.card' E
  have h2nat : ((2 : ℕ) : E) = 0 := by simpa using h2
  have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp h2nat
  have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  have heven : Even (Nat.card E) := by
    rw [Nat.card_eq_fintype_card, hcard, hpeq]
    exact even_two.pow_of_ne_zero n.ne_zero
  exact (Nat.not_even_iff_odd.mpr hodd) heven

end Quadratic

section Witnesses

private theorem finrank_zmod_three_galoisField_three_three :
    Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
  GaloisField.finrank 3 (by decide)

private theorem two_ne_zero_galoisField_three_three : (2 : GaloisField 3 3) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : GaloisField 3 3) = 0 := by simpa using h
  rw [CharP.cast_eq_zero_iff (GaloisField 3 3) 3] at h'
  omega

/-- Concrete positive witness: $X^2$ is a planar polynomial over `GaloisField 3 3`. -/
theorem isPlanar_X_sq_galoisField_three_three :
    Polynomial.IsPlanar (X ^ 2 : (GaloisField 3 3)[X]) := by
  refine isPlanar_X_sq_of_odd_card ?_
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 3),
    finrank_zmod_three_galoisField_three_three, Nat.card_zmod]
  decide

/-- Concrete Dickson determinant witness for $X^4$ over `GaloisField 3 3` over `ZMod 3`:
for every $\varepsilon \neq 0$,
$\det D_{\mathbb{F}_3}(\varepsilon^3, \varepsilon, 0) = 2 \varepsilon^{13} \neq 0$. -/
theorem det_dicksonMatrix_X_pow_four_galoisField_three_three
    (ε : GaloisField 3 3) (hε : ε ≠ 0) :
    (dicksonMatrix (Nat.card (ZMod 3)) ![ε ^ 3, ε, 0]).det ≠ 0 := by
  rw [Nat.card_zmod, dicksonMatrix_fin_three, Matrix.det_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Nat.reducePow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, mul_zero, sub_zero,
    zero_mul, add_zero]
  have h27 : ε ^ 27 = ε := by
    let _ := Fintype.ofFinite (GaloisField 3 3)
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hcard : Fintype.card (GaloisField 3 3) = 27 := by
      rw [← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 3),
        finrank_zmod_three_galoisField_three_three, Nat.card_zmod]
      norm_num
    simpa [hcard] using _root_.FiniteField.pow_card ε
  have h27' : (ε ^ 3) ^ 9 = ε := by
    calc (ε ^ 3) ^ 9 = ε ^ 27 := by ring
      _ = ε := h27
  have hdet : ε ^ 3 * (ε ^ 3) ^ 3 * (ε ^ 3) ^ 9 + ε * ε ^ 3 * ε ^ 9 = 2 * ε ^ 13 := by
    rw [h27']
    ring
  rw [hdet]
  exact mul_ne_zero two_ne_zero_galoisField_three_three (pow_ne_zero 13 hε)

/-- Concrete positive witness: the Dembowski–Ostrom polynomial $X^4$ is planar over
`GaloisField 3 3`. -/
theorem isPlanar_X_pow_four_galoisField_three_three :
    Polynomial.IsPlanar (X ^ 4 : (GaloisField 3 3)[X]) := by
  refine (isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq
    finrank_zmod_three_galoisField_three_three
    (c := fun ε : GaloisField 3 3 ↦ ![ε ^ 3, ε, 0]) ?_).mpr
    det_dicksonMatrix_X_pow_four_galoisField_three_three
  intro ε _
  have hdiff := Polynomial.X_add_C_pow_add_sub_X_pow_sub_C (F := ZMod 3) ε 0 1
  rw [Nat.card_zmod, pow_zero, pow_one] at hdiff
  have h4 : (X ^ 4 : (GaloisField 3 3)[X]).comp (X + C ε) - X ^ 4 - C (ε ^ 4) =
      C (ε ^ 3) * X + C ε * X ^ 3 := by
    rw [X_pow_comp]
    simpa [show (1 + 3 : ℕ) = 4 by norm_num, pow_one, add_comm] using hdiff
  have hev : (X ^ 4 : (GaloisField 3 3)[X]).eval ε = ε ^ 4 := by simp
  have h0 : (![ε ^ 3, ε, 0] : Fin 3 → GaloisField 3 3) 0 = ε ^ 3 := rfl
  have h1 : (![ε ^ 3, ε, 0] : Fin 3 → GaloisField 3 3) 1 = ε := rfl
  have h2 : (![ε ^ 3, ε, 0] : Fin 3 → GaloisField 3 3) 2 = 0 := rfl
  rw [hev, h4, Polynomial.qLinearizedFin_fin_three, Nat.card_zmod, h0, h1, h2]
  simp only [map_zero, zero_mul, zero_add]
  ring

/-- Concrete separation witness: $X^4$ is planar over `GaloisField 3 3`, yet is not a permutation
polynomial of `GaloisField 3 3` since $(-1)^4 = 1^4$. -/
theorem not_isPermutation_X_pow_four_galoisField_three_three :
    ¬ (X ^ 4 : (GaloisField 3 3)[X]).IsPermutation := by
  intro hperm
  have heq : (X ^ 4 : (GaloisField 3 3)[X]).eval (-1) = (X ^ 4 : (GaloisField 3 3)[X]).eval 1 := by
    simp only [eval_pow, eval_X]
    norm_num
  have h1 : (-1 : GaloisField 3 3) = 1 := hperm.1 heq
  apply two_ne_zero_galoisField_three_three
  linear_combination -h1

/-- Concrete negative witness in characteristic $2$: $X^2$ is not planar over
`GaloisField 2 2`. -/
theorem not_isPlanar_X_sq_galoisField_two_two :
    ¬ Polynomial.IsPlanar (X ^ 2 : (GaloisField 2 2)[X]) :=
  not_polynomial_isPlanar_of_char_two _

/-- Concrete negative witness in characteristic $2$: $X^3$ is not planar over
`GaloisField 2 2`. -/
theorem not_isPlanar_X_pow_three_galoisField_two_two :
    ¬ Polynomial.IsPlanar (X ^ 3 : (GaloisField 2 2)[X]) :=
  not_polynomial_isPlanar_of_char_two _

/-- Concrete negative witness in characteristic $2$: $X^3$ is not planar over
`GaloisField 2 3`. -/
theorem not_isPlanar_X_pow_three_galoisField_two_three :
    ¬ Polynomial.IsPlanar (X ^ 3 : (GaloisField 2 3)[X]) :=
  not_polynomial_isPlanar_of_char_two _

end Witnesses

end FiniteField

end PaperLib
