module

public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.Decomposition

/-!
# Linear Polynomials, Polynomial Composition Rigidity, and GTZ Decomposability

This module develops linear polynomials, formal linear compositional inverses, polynomial
composition linear rigidity over fields of characteristic zero, and Ghioca–Tucker–Zieve algebraic
curve decomposability over field extensions:
1. Linear polynomials (`Polynomial.IsLinear`), invertible affine composition identities over
   commutative rings (`Polynomial.linear_comp_linear`, `Polynomial.inv_linear_comp_linear`,
   `Polynomial.linear_comp_inv_linear`), formal linear compositional inverses over fields
   (`Polynomial.linearInv`), and right-cancellation of polynomial composition by nonconstant
   polynomials (`Polynomial.eq_of_comp_eq_of_natDegree_pos`).
2. Subleading-coefficient formulas for differences of monic polynomial compositions
   (`Polynomial.coeff_comp_sub_comp_of_monic_eq_natDegree`, `Polynomial.eq_of_monic_comp_eq_comp`)
   and explicit choice-free polynomial composition linear rigidity (`Polynomial.rigidityLinear`,
   `Polynomial.rigidityLinear_comp_eq`, `Polynomial.comp_rigidityLinear_eq`,
   `Polynomial.eq_comp_linearInv_rigidityLinear`, `Polynomial.exists_linear_of_comp_eq_comp`) built
   on `TauCeti`'s `Polynomial.eq_C_mul_add_C_of_comp_eq_comp`.
3. Ghioca–Tucker–Zieve curve decomposability (`Polynomial.IsGTZDecomposableWith`) together with its
   degree equality, symmetry, linear inner-factor invariance, algebraic composition-rigidity
   reductions (`Polynomial.isGTZDecomposableWith_of_map_comp_eq`,
   `Polynomial.isGTZDecomposableWith_of_map_comp_eq_of_inner_comp_eq`), and affine parameter
   evaluation (`Polynomial.eval_linearInv_eq_of_comp_eq`).

## Main declarations
- `Polynomial.IsLinear`: predicate asserting $\mathrm{natDegree}(p) = 1$.
- `Polynomial.linearInv`: formal linear compositional inverse
  $\mathrm{leadingCoeff}(l)^{-1}(X - \mathrm{coeff}(l, 0))$ over a field.
- `Polynomial.rigidityLinear`: explicit affine intertwining polynomial relating equal-degree
  nonconstant right composition factors over a characteristic-zero field.
- `Polynomial.IsGTZDecomposableWith`: Ghioca–Tucker–Zieve curve decomposability of $(F, G)$ with
  inner factor $H$ over an extension field $L / K$.

## Source correspondence
- Section: polynomial composition rigidity and curve
  decompositions
- Definition: `Polynomial.IsLinear`,
  `Polynomial.isLinear_def`, `Polynomial.isLinear_iff`, `Polynomial.IsLinear.natDegree_eq`,
  `Polynomial.isLinear_iff_exists_C_mul_X_add_C`, `Polynomial.IsLinear.ne_zero`,
  `Polynomial.IsLinear.leadingCoeff_ne_zero`, `Polynomial.eq_C_mul_X_add_C_of_natDegree_eq_one`,
  `Polynomial.natDegree_C_mul_X_add_C`, `Polynomial.linear_comp_linear`,
  `Polynomial.inv_linear_comp_linear`, `Polynomial.linear_comp_inv_linear`,
  `Polynomial.linearInv`, `Polynomial.linearInv_def`, `Polynomial.linearInv_eq_C_mul_X_add_C`,
  `Polynomial.linearInv_eq_ringInverse`, `Polynomial.linearInv_C_mul_X_add_C`
- Lemma: `Polynomial.isLinear_X`,
  `Polynomial.isLinear_X_add_one`, `Polynomial.exists_isLinear`,
  `Polynomial.not_isLinear_X_sq`, `Polynomial.exists_not_isLinear`,
  `Polynomial.isLinear_C_mul_X_add_C_of_isUnit`, `Polynomial.IsLinear.comp`,
  `Polynomial.IsLinear.map`, `Polynomial.comp_eq_zero_iff_of_natDegree_pos`,
  `Polynomial.eq_of_comp_eq_of_natDegree_pos`, `Polynomial.comp_left_inj_of_natDegree_pos`,
  `Polynomial.natDegree_eq_mul_of_map_eq_comp_comp`,
  `Polynomial.one_le_natDegree_left_of_map_eq_comp_comp`,
  `Polynomial.one_le_natDegree_right_of_map_eq_comp_comp`,
  `Polynomial.one_lt_natDegree_left_of_natDegree_lt`,
  `Polynomial.natDegree_linearInv`, `Polynomial.IsLinear.linearInv`,
  `Polynomial.comp_linearInv`, `Polynomial.linearInv_comp`,
  `Polynomial.eval_linearInv_eval`, `Polynomial.eval_eval_linearInv`,
  `Polynomial.comp_linearInv_eq_iff`
- Theorem:
  `Polynomial.coeff_comp_sub_comp_of_monic_eq_natDegree`, `Polynomial.coeff_pred_comp_X_add_C`,
  `Polynomial.natDegree_eq_of_comp_eq_comp`, `Polynomial.eq_of_monic_comp_eq_comp`,
  `Polynomial.rigidityLinear`, `Polynomial.rigidityLinear_def`,
  `Polynomial.rigidityLinear_of_ne_zero`, `Polynomial.natDegree_rigidityLinear`,
  `Polynomial.isLinear_rigidityLinear`, `Polynomial.rigidityLinear_comp_eq`,
  `Polynomial.comp_rigidityLinear_eq`, `Polynomial.eq_comp_linearInv_rigidityLinear`,
  `Polynomial.eq_rigidityLinear_of_comp_eq`, `Polynomial.exists_linear_of_comp_eq_comp`
- Theorem: `Polynomial.IsGTZDecomposableWith`,
  `Polynomial.isGTZDecomposableWith_def`, `Polynomial.isGTZDecomposableWith_iff`,
  `Polynomial.IsGTZDecomposableWith.natDegree_eq`,
  `Polynomial.isGTZDecomposableWith_X_add_one_pow_four`,
  `Polynomial.exists_isGTZDecomposableWith`, `Polynomial.not_isGTZDecomposableWith_X_sq_X_cube`,
  `Polynomial.exists_not_isGTZDecomposableWith`, `Polynomial.IsGTZDecomposableWith.symm`,
  `Polynomial.IsGTZDecomposableWith.of_comp_linear`,
  `Polynomial.IsGTZDecomposableWith.of_comp_eq_comp`,
  `Polynomial.isGTZDecomposableWith_of_map_comp_eq`,
  `Polynomial.isGTZDecomposableWith_of_map_comp_eq_of_inner_comp_eq`,
  `Polynomial.eval_linearInv_eq_of_comp_eq`
-/

@[expose] public section

namespace Polynomial

section LinearPolynomials

variable {R : Type*} [Semiring R]

/-- A polynomial $p \in R[X]$ over a semiring $R$ is linear if $\mathrm{natDegree}(p) = 1$. -/
def IsLinear (p : R[X]) : Prop := p.natDegree = 1

/-- Definitional equality for `Polynomial.IsLinear`. -/
lemma isLinear_def (p : R[X]) : p.IsLinear = (p.natDegree = 1) := rfl

/-- Simp characterization of `Polynomial.IsLinear`. -/
@[simp, grind =]
theorem isLinear_iff (p : R[X]) : p.IsLinear ↔ p.natDegree = 1 := Iff.rfl

/-- Projection extracting $\mathrm{natDegree}(p) = 1$ from `Polynomial.IsLinear`. -/
theorem IsLinear.natDegree_eq {p : R[X]} (hp : p.IsLinear) : p.natDegree = 1 := hp

/-- Over a semiring $R$, a polynomial $p \in R[X]$ is linear if and only if $p = a X + b$ for some
$a \ne 0$ and $b \in R$. -/
theorem isLinear_iff_exists_C_mul_X_add_C {p : R[X]} :
    p.IsLinear ↔ ∃ a, a ≠ 0 ∧ ∃ b, C a * X + C b = p :=
  Polynomial.natDegree_eq_one

/-- Every linear polynomial over a semiring is nonzero. -/
theorem IsLinear.ne_zero {p : R[X]} (hp : p.IsLinear) : p ≠ 0 := by
  rintro rfl
  simp [IsLinear] at hp

/-- Every linear polynomial over a semiring has nonzero leading coefficient. -/
theorem IsLinear.leadingCoeff_ne_zero {p : R[X]} (hp : p.IsLinear) : p.leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero

/-- The indeterminate $X \in R[X]$ over a nontrivial semiring $R$ is linear. -/
theorem isLinear_X [Nontrivial R] : (X : R[X]).IsLinear := by simp

/-- The non-identity affine shift $X + 1 \in R[X]$ over a nontrivial semiring $R$ is linear. -/
theorem isLinear_X_add_one [Nontrivial R] : (X + 1 : R[X]).IsLinear := natDegree_X_add_C 1

/-- Over any nontrivial semiring $R$, there exists a non-identity linear polynomial in $R[X]$. -/
theorem exists_isLinear [Nontrivial R] : ∃ p : R[X], p ≠ X ∧ p.IsLinear :=
  ⟨X + 1, fun h ↦ by
    have h0 := congrArg (fun q : R[X] ↦ q.coeff 0) h
    simp at h0, isLinear_X_add_one⟩

/-- Over any nontrivial semiring $R$, the quadratic polynomial $X^2 \in R[X]$ is not linear. -/
theorem not_isLinear_X_sq [Nontrivial R] : ¬ (X ^ 2 : R[X]).IsLinear := by
  simp [IsLinear]

/-- Over any nontrivial semiring $R$, there exists a polynomial of natural degree at least $2$ in
$R[X]$ that is not linear. -/
theorem exists_not_isLinear [Nontrivial R] : ∃ p : R[X], 2 ≤ p.natDegree ∧ ¬ p.IsLinear :=
  ⟨X ^ 2, by simp, not_isLinear_X_sq⟩

/-- Any polynomial $p \in R[X]$ over a semiring $R$ of natural degree $1$ equals
$C(\mathrm{leadingCoeff}(p)) X + C(\mathrm{coeff}(p, 0))$. -/
theorem eq_C_mul_X_add_C_of_natDegree_eq_one {p : R[X]} (hp : p.natDegree = 1) :
    p = C p.leadingCoeff * X + C (p.coeff 0) := by
  rw [leadingCoeff, hp]
  exact eq_X_add_C_of_natDegree_le_one hp.le

/-- For $a \ne 0$ and $b \in R$ in a semiring $R$, the affine polynomial $a X + b$ has natural
degree $1$. -/
theorem natDegree_C_mul_X_add_C {a : R} (ha : a ≠ 0) (b : R) :
    (C a * X + C b).natDegree = 1 :=
  Polynomial.natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩

/-- Over a nontrivial semiring $R$, an affine polynomial $a X + b$ with $a \in R^\times$ is
linear. -/
theorem isLinear_C_mul_X_add_C_of_isUnit [Nontrivial R] {a : R} (ha : IsUnit a) (b : R) :
    (C a * X + C b).IsLinear :=
  natDegree_C_mul_X_add_C ha.ne_zero b

/-- Over a semiring with no zero divisors, the composition of two linear polynomials is linear. -/
theorem IsLinear.comp [NoZeroDivisors R] {p q : R[X]} (hp : p.IsLinear) (hq : q.IsLinear) :
    (p.comp q).IsLinear := by
  rw [isLinear_iff, natDegree_comp, hp.natDegree_eq, hq.natDegree_eq, mul_one]

/-- Linearity of a polynomial is preserved under an injective semiring homomorphism. -/
theorem IsLinear.map {S : Type*} [Semiring S] (f : R →+* S) (hf : Function.Injective f)
    {p : R[X]} (hp : p.IsLinear) : (p.map f).IsLinear := by
  rw [isLinear_iff, natDegree_map_eq_of_injective hf, hp.natDegree_eq]

end LinearPolynomials

section AffineComposition

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, the composition of two affine polynomials satisfies
$(C(c) X + C(d)) \circ (C(a) X + C(b)) = C(c a) X + C(c b + d)$. -/
theorem linear_comp_linear (a b c d : R) :
    (C c * X + C d).comp (C a * X + C b) = C (c * a) * X + C (c * b + d) := by
  simp only [add_comp, mul_comp, C_comp, X_comp, C_add, C_mul]
  ring

/-- Over a commutative ring $R$, the inverse affine polynomial
$C(\mathrm{Ring.inverse}(a)) X + C(-\mathrm{Ring.inverse}(a) b)$ is a left compositional inverse to
$C(a) X + C(b)$ whenever $a \in R^\times$ is a unit. -/
theorem inv_linear_comp_linear {a : R} (ha : IsUnit a) (b : R) :
    (C (Ring.inverse a) * X + C (-Ring.inverse a * b)).comp (C a * X + C b) = X := by
  rw [linear_comp_linear, Ring.inverse_mul_cancel a ha]
  have h0 : Ring.inverse a * b + -Ring.inverse a * b = 0 := by ring
  rw [h0, C_1, C_0, one_mul, add_zero]

/-- Over a commutative ring $R$, the affine polynomial $C(a) X + C(b)$ composed on the right with
$C(\mathrm{Ring.inverse}(a)) X + C(-\mathrm{Ring.inverse}(a) b)$ equals $X$ whenever
$a \in R^\times$ is a unit. -/
theorem linear_comp_inv_linear {a : R} (ha : IsUnit a) (b : R) :
    (C a * X + C b).comp (C (Ring.inverse a) * X + C (-Ring.inverse a * b)) = X := by
  rw [linear_comp_linear, Ring.mul_inverse_cancel a ha]
  have h0 : a * (-Ring.inverse a * b) + b = 0 := by
    calc
      a * (-Ring.inverse a * b) + b = -(a * Ring.inverse a) * b + b := by ring
      _ = -1 * b + b := by rw [Ring.mul_inverse_cancel a ha]
      _ = 0 := by ring
  rw [h0, C_1, C_0, one_mul, add_zero]

end AffineComposition

section CompositionCancellation

/-- Over a semiring $R$ with no zero divisors, composing a polynomial $P \in R[X]$ on the right
with a polynomial $D \in R[X]$ of natural degree $\mathrm{natDegree}(D) \ge 1$ yields zero if and
only if $P = 0$. -/
theorem comp_eq_zero_iff_of_natDegree_pos {R : Type*} [Semiring R] [NoZeroDivisors R]
    {P D : R[X]} (hD : 1 ≤ D.natDegree) :
    P.comp D = 0 ↔ P = 0 := by
  rw [Polynomial.comp_eq_zero_iff]
  refine ⟨fun h ↦ h.resolve_right fun ⟨_, hDC⟩ ↦ ?_, Or.inl⟩
  have hdeg := congrArg natDegree hDC
  rw [natDegree_C] at hdeg
  omega

/-- Over a ring $R$ with no zero divisors, right-composition by a polynomial $D \in R[X]$ of
natural degree $\mathrm{natDegree}(D) \ge 1$ is right-cancellative:
$A \circ D = C \circ D \implies A = C$. -/
theorem eq_of_comp_eq_of_natDegree_pos {R : Type*} [Ring R] [NoZeroDivisors R]
    {A C D : R[X]} (hD : 1 ≤ D.natDegree) (h : A.comp D = C.comp D) : A = C := by
  rw [← sub_eq_zero, ← comp_eq_zero_iff_of_natDegree_pos hD, sub_comp, h, sub_self]

/-- Over a ring $R$ with no zero divisors, for any $D \in R[X]$ with $\mathrm{natDegree}(D) \ge 1$
and any $A, C \in R[X]$, $A \circ D = C \circ D$ if and only if $A = C$. -/
theorem comp_left_inj_of_natDegree_pos {R : Type*} [Ring R] [NoZeroDivisors R]
    {D : R[X]} (hD : 1 ≤ D.natDegree) {A C : R[X]} :
    A.comp D = C.comp D ↔ A = C :=
  ⟨eq_of_comp_eq_of_natDegree_pos hD, fun h ↦ h ▸ rfl⟩

/-- Along an injective semiring homomorphism $f : R \to S$ into a semiring $S$ with no zero
divisors, if $F_S = (E \circ H) \circ a$ with $\mathrm{natDegree}(a) = 1$, then
$\mathrm{natDegree}(F) = \mathrm{natDegree}(E) \cdot \mathrm{natDegree}(H)$. -/
theorem natDegree_eq_mul_of_map_eq_comp_comp {R S : Type*} [Semiring R] [Semiring S]
    [NoZeroDivisors S] {f : R →+* S} (hf : Function.Injective f) {F : R[X]} {E H a : S[X]}
    (ha : a.natDegree = 1) (hF : F.map f = (E.comp H).comp a) :
    F.natDegree = E.natDegree * H.natDegree := by
  have hdeg : (F.map f).natDegree = ((E.comp H).comp a).natDegree := congrArg natDegree hF
  rw [natDegree_map_eq_of_injective hf, natDegree_comp, natDegree_comp, ha, mul_one] at hdeg
  exact hdeg

/-- Along an injective semiring homomorphism $f : R \to S$ into a semiring $S$ with no zero
divisors, if $F_S = (E \circ H) \circ a$ with $\mathrm{natDegree}(F) \ge 1$ and
$\mathrm{natDegree}(a) = 1$, then $\mathrm{natDegree}(E) \ge 1$. -/
theorem one_le_natDegree_left_of_map_eq_comp_comp {R S : Type*} [Semiring R] [Semiring S]
    [NoZeroDivisors S] {f : R →+* S} (hf : Function.Injective f) {F : R[X]} {E H a : S[X]}
    (hFdeg : 1 ≤ F.natDegree) (ha : a.natDegree = 1) (hF : F.map f = (E.comp H).comp a) :
    1 ≤ E.natDegree := by
  have hmul := natDegree_eq_mul_of_map_eq_comp_comp hf ha hF
  rcases Nat.eq_zero_or_pos E.natDegree with h0 | hpos
  · rw [h0, zero_mul] at hmul
    omega
  · exact hpos

/-- Along an injective semiring homomorphism $f : R \to S$ into a semiring $S$ with no zero
divisors, if $F_S = (E \circ H) \circ a$ with $\mathrm{natDegree}(F) \ge 1$ and
$\mathrm{natDegree}(a) = 1$, then $\mathrm{natDegree}(H) \ge 1$. -/
theorem one_le_natDegree_right_of_map_eq_comp_comp {R S : Type*} [Semiring R] [Semiring S]
    [NoZeroDivisors S] {f : R →+* S} (hf : Function.Injective f) {F : R[X]} {E H a : S[X]}
    (hFdeg : 1 ≤ F.natDegree) (ha : a.natDegree = 1) (hF : F.map f = (E.comp H).comp a) :
    1 ≤ H.natDegree := by
  have hmul := natDegree_eq_mul_of_map_eq_comp_comp hf ha hF
  rcases Nat.eq_zero_or_pos H.natDegree with h0 | hpos
  · rw [h0, mul_zero] at hmul
    omega
  · exact hpos

/-- Along an injective semiring homomorphism $f : R \to S$ into a semiring $S$ with no zero
divisors, if $F_S = (E \circ H) \circ a$ with $\mathrm{natDegree}(H) < \mathrm{natDegree}(F)$ and
$\mathrm{natDegree}(a) = 1$, then $1 < \mathrm{natDegree}(E)$. -/
theorem one_lt_natDegree_left_of_natDegree_lt {R S : Type*} [Semiring R] [Semiring S]
    [NoZeroDivisors S] {f : R →+* S} (hf : Function.Injective f) {F : R[X]} {E H a : S[X]}
    (hHF : H.natDegree < F.natDegree) (ha : a.natDegree = 1) (hF : F.map f = (E.comp H).comp a) :
    1 < E.natDegree := by
  have hmul := natDegree_eq_mul_of_map_eq_comp_comp hf ha hF
  by_contra! hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, zero_mul] at hmul
    omega
  · rw [h1, one_mul] at hmul
    omega

/-- Over a semiring $R$ with no zero divisors, if $A, B, C, D \in R[X]$ satisfy
$A \circ B = C \circ D$ and $\mathrm{natDegree}(B) = \mathrm{natDegree}(D) \ge 1$, then
$\mathrm{natDegree}(A) = \mathrm{natDegree}(C)$. -/
theorem natDegree_eq_of_comp_eq_comp {R : Type*} [Semiring R] [NoZeroDivisors R]
    {A B C D : R[X]} (hD : 1 ≤ D.natDegree) (hBD : B.natDegree = D.natDegree)
    (hcomp : A.comp B = C.comp D) :
    A.natDegree = C.natDegree := by
  have hdeg : (A.comp B).natDegree = (C.comp D).natDegree := congrArg natDegree hcomp
  rw [natDegree_comp, natDegree_comp, hBD] at hdeg
  exact Nat.eq_of_mul_eq_mul_right (by omega) hdeg

end CompositionCancellation

section LinearPolynomialInverse

variable {K : Type*} [Field K]

/-- For a polynomial $l \in K[X]$ over a field $K$, its formal linear inverse is
$\mathrm{leadingCoeff}(l)^{-1} (X - \mathrm{coeff}(l, 0))$. When $\mathrm{natDegree}(l) = 1$, this
is the two-sided compositional inverse of $l$. -/
noncomputable def linearInv (l : K[X]) : K[X] :=
  C l.leadingCoeff⁻¹ * (X - C (l.coeff 0))

/-- Explicit equational unfolding of `Polynomial.linearInv`. -/
lemma linearInv_def (l : K[X]) : l.linearInv = C l.leadingCoeff⁻¹ * (X - C (l.coeff 0)) := rfl

/-- Affine expansion $l^{-1}(X) = a^{-1} X - a^{-1} b$ of `Polynomial.linearInv`. -/
theorem linearInv_eq_C_mul_X_add_C (l : K[X]) :
    l.linearInv = C l.leadingCoeff⁻¹ * X + C (-(l.leadingCoeff⁻¹ * l.coeff 0)) := by
  rw [linearInv_def, mul_sub, ← C_mul, sub_eq_add_neg, ← C_neg]

/-- Expression of `Polynomial.linearInv` via `Ring.inverse` on the leading coefficient:
$C(\mathrm{Ring.inverse}(\mathrm{lc}(l))) X + C(-\mathrm{Ring.inverse}(\mathrm{lc}(l))\,
\mathrm{coeff}(l, 0))$. -/
theorem linearInv_eq_ringInverse (l : K[X]) :
    l.linearInv =
      C (Ring.inverse l.leadingCoeff) * X + C (-Ring.inverse l.leadingCoeff * l.coeff 0) := by
  rw [linearInv_eq_C_mul_X_add_C, Ring.inverse_eq_inv', neg_mul]

/-- Explicit affine formula for `Polynomial.linearInv` on $a X + b$ when $a \ne 0$. -/
theorem linearInv_C_mul_X_add_C {a : K} (ha : a ≠ 0) (b : K) :
    (C a * X + C b).linearInv = C a⁻¹ * X + C (-(a⁻¹ * b)) := by
  have hlc : (C a * X + C b).leadingCoeff = a := by
    rw [leadingCoeff, natDegree_C_mul_X_add_C ha b]
    simp
  rw [linearInv_eq_C_mul_X_add_C, hlc]
  simp

/-- The compositional inverse of a linear polynomial over a field $K$ has natural degree $1$. -/
@[simp, grind =]
theorem natDegree_linearInv {l : K[X]} (hl : l.natDegree = 1) : l.linearInv.natDegree = 1 := by
  rw [linearInv_eq_C_mul_X_add_C]
  exact natDegree_C_mul_X_add_C (inv_ne_zero (IsLinear.leadingCoeff_ne_zero hl)) _

/-- The compositional inverse of a linear polynomial over a field $K$ is linear. -/
theorem IsLinear.linearInv {l : K[X]} (hl : l.IsLinear) : l.linearInv.IsLinear :=
  natDegree_linearInv hl

/-- For any linear polynomial $l \in K[X]$ over a field $K$, $l \circ l^{-1} = X$. -/
@[simp, grind =]
theorem comp_linearInv {l : K[X]} (hl : l.natDegree = 1) : l.comp l.linearInv = X := by
  have ha : IsUnit l.leadingCoeff := (IsLinear.leadingCoeff_ne_zero hl).isUnit
  rw [linearInv_eq_ringInverse]
  conv_lhs => lhs; rw [eq_C_mul_X_add_C_of_natDegree_eq_one hl]
  exact linear_comp_inv_linear ha (l.coeff 0)

/-- For any linear polynomial $l \in K[X]$ over a field $K$, $l^{-1} \circ l = X$. -/
@[simp, grind =]
theorem linearInv_comp {l : K[X]} (hl : l.natDegree = 1) : l.linearInv.comp l = X := by
  have ha : IsUnit l.leadingCoeff := (IsLinear.leadingCoeff_ne_zero hl).isUnit
  rw [linearInv_eq_ringInverse]
  conv_lhs => rhs; rw [eq_C_mul_X_add_C_of_natDegree_eq_one hl]
  exact inv_linear_comp_linear ha (l.coeff 0)

/-- Evaluating $l^{-1}$ at $l(x)$ recovers $x$ for any linear polynomial $l \in K[X]$. -/
@[simp, grind =]
theorem eval_linearInv_eval {l : K[X]} (hl : l.natDegree = 1) (x : K) :
    l.linearInv.eval (l.eval x) = x := by
  rw [← eval_comp, linearInv_comp hl, eval_X]

/-- Evaluating $l$ at $l^{-1}(x)$ recovers $x$ for any linear polynomial $l \in K[X]$. -/
@[simp, grind =]
theorem eval_eval_linearInv {l : K[X]} (hl : l.natDegree = 1) (x : K) :
    l.eval (l.linearInv.eval x) = x := by
  rw [← eval_comp, comp_linearInv hl, eval_X]

/-- Right-composing by $l^{-1}$ for a linear $l \in K[X]$ over a field $K$ is equivalent to
right-composing the other side by $l$. -/
theorem comp_linearInv_eq_iff {l : K[X]} (hl : l.natDegree = 1) (A C : K[X]) :
    C.comp l.linearInv = A ↔ C = A.comp l :=
  ⟨by rintro rfl; rw [comp_assoc, linearInv_comp hl, comp_X],
   by rintro rfl; rw [comp_assoc, comp_linearInv hl, comp_X]⟩

end LinearPolynomialInverse

section MonicCompositionDifference

variable {R : Type*} [CommRing R]

private lemma monic_pow_mul_pow_sub {U V : R[X]} (hU : U.Monic) (hV : V.Monic) {n i : ℕ} :
    (U ^ i * V ^ (n - 1 - i)).Monic :=
  (hU.pow i).mul (hV.pow (n - 1 - i))

private lemma natDegree_pow_mul_pow_sub {U V : R[X]} (hU : U.Monic) (hV : V.Monic)
    {d : ℕ} (hUd : U.natDegree = d) (hVd : V.natDegree = d) {n i : ℕ} (hi : i < n) :
    (U ^ i * V ^ (n - 1 - i)).natDegree = (n - 1) * d := by
  rw [(hU.pow i).natDegree_mul (hV.pow (n - 1 - i)), hU.natDegree_pow, hV.natDegree_pow,
    hUd, hVd, ← add_mul, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hi)]

private lemma natDegree_geomSum₂_le {U V : R[X]} (hU : U.Monic) (hV : V.Monic)
    {d : ℕ} (hUd : U.natDegree = d) (hVd : V.natDegree = d) (n : ℕ) :
    (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)).natDegree ≤ (n - 1) * d := by
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun i hi ↦
    (natDegree_pow_mul_pow_sub hU hV hUd hVd (Finset.mem_range.mp hi)).le⟩

private lemma coeff_geomSum₂_pred_mul {U V : R[X]} (hU : U.Monic) (hV : V.Monic)
    {d n : ℕ} (hn : 1 ≤ n) (hUd : U.natDegree = d) (hVd : V.natDegree = d) :
    (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)).coeff ((n - 1) * d) = (n : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  rw [finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (U ^ i * V ^ (k - i)).coeff (k * d) = 1 := fun i hi ↦ by
    have hdeg := natDegree_pow_mul_pow_sub hU hV hUd hVd (Finset.mem_range.mp hi)
    simp only [Nat.add_sub_cancel] at hdeg
    rw [← hdeg, coeff_natDegree]
    simpa only [Nat.add_sub_cancel] using (monic_pow_mul_pow_sub (n := k + 1) hU hV).leadingCoeff
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]

private lemma coeff_pow_sub_pow_eq_zero_of_lt {U V : R[X]} (hU : U.Monic) (hV : V.Monic)
    {d r : ℕ} (hd : 1 ≤ d) (hUd : U.natDegree = d) (hVd : V.natDegree = d)
    (hr : (U - V).natDegree ≤ r) {m n : ℕ} (hnm : n < m) :
    (U ^ n - V ^ n).coeff ((m - 1) * d + r) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [← geom_sum₂_mul]
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have hle : (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)).natDegree +
        (U - V).natDegree ≤ (n - 1) * d + r :=
      add_le_add (natDegree_geomSum₂_le hU hV hUd hVd n) hr
    have h2 : (n - 1) * d + 1 * d ≤ (m - 1) * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right d (by omega)
    exact hle.trans_lt (by omega)

private lemma coeff_pow_sub_pow_of_monic_eq_natDegree {U V : R[X]} (hU : U.Monic) (hV : V.Monic)
    {d r m : ℕ} (hm : 1 ≤ m) (hUd : U.natDegree = d) (hVd : V.natDegree = d)
    (hr : (U - V).natDegree ≤ r) :
    (U ^ m - V ^ m).coeff ((m - 1) * d + r) = (m : R) * (U - V).coeff r := by
  rw [← geom_sum₂_mul,
    coeff_mul_add_eq_of_natDegree_le (natDegree_geomSum₂_le hU hV hUd hVd m) hr,
    coeff_geomSum₂_pred_mul hU hV hm hUd hVd]

/-- Let $R$ be a commutative ring, let $m \ge 1$, and let $U, V \in R[X]$ be monic polynomials of
the same positive degree $d \ge 1$ with $\mathrm{natDegree}(U - V) \le r$. For any $P \in R[X]$ of
degree $\mathrm{natDegree}(P) \le m$, the coefficient of $X^{(m - 1) d + r}$ in
$P \circ U - P \circ V$ is $\mathrm{coeff}(P, m) \cdot m \cdot \mathrm{coeff}(U - V, r)$. -/
theorem coeff_comp_sub_comp_of_monic_eq_natDegree {P U V : R[X]} (hU : U.Monic) (hV : V.Monic)
    {d r m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hUd : U.natDegree = d) (hVd : V.natDegree = d)
    (hr : (U - V).natDegree ≤ r) (hPm : P.natDegree ≤ m) :
    (P.comp U - P.comp V).coeff ((m - 1) * d + r) =
      P.coeff m * ((m : R) * (U - V).coeff r) := by
  have hPsum : P = ∑ i ∈ Finset.range (m + 1), C (P.coeff i) * X ^ i :=
    P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hPm)
  conv_lhs =>
    rw [hPsum, sum_comp, sum_comp, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
      coeff_add, finsetSum_coeff]
  have hzero : ∀ i ∈ Finset.range m,
      ((C (P.coeff i) * X ^ i).comp U - (C (P.coeff i) * X ^ i).comp V).coeff
        ((m - 1) * d + r) = 0 := fun i hi ↦ by
    rw [mul_comp, C_comp, X_pow_comp, mul_comp, C_comp, X_pow_comp, ← mul_sub, coeff_C_mul,
      coeff_pow_sub_pow_eq_zero_of_lt hU hV hd hUd hVd hr (Finset.mem_range.mp hi), mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add, mul_comp, C_comp, X_pow_comp, mul_comp, C_comp,
    X_pow_comp, ← mul_sub, coeff_C_mul,
    coeff_pow_sub_pow_of_monic_eq_natDegree hU hV hm hUd hVd hr]

/-- For a monic polynomial $P \in R[X]$ of degree $m \ge 1$ over a nontrivial commutative ring $R$
and any $c \in R$, the coefficient of $X^{m - 1}$ in $P(X + c)$ is
$\mathrm{coeff}(P, m - 1) + m c$. -/
theorem coeff_pred_comp_X_add_C [Nontrivial R] {P : R[X]} (hP : P.Monic) {m : ℕ}
    (hm : 1 ≤ m) (hPm : P.natDegree = m) (c : R) :
    (P.comp (X + C c)).coeff (m - 1) = P.coeff (m - 1) + (m : R) * c := by
  subst hPm
  have hdiff : X + C c - X = C c := add_sub_cancel_left X (C c)
  have hr : (X + C c - X).natDegree ≤ 0 := by
    rw [hdiff]
    exact natDegree_C c ▸ le_rfl
  have hcoeff := coeff_comp_sub_comp_of_monic_eq_natDegree (monic_X_add_C c) monic_X hm
    (le_rfl : 1 ≤ 1) (natDegree_X_add_C c) natDegree_X hr (le_rfl : P.natDegree ≤ P.natDegree)
  rw [mul_one, add_zero, comp_X, coeff_sub, hdiff, coeff_C_zero, coeff_natDegree,
    hP.leadingCoeff, one_mul] at hcoeff
  exact sub_eq_iff_eq_add'.mp hcoeff

private lemma coeff_sub_eq_zero_of_monic_of_coeff_pred_eq {P Q : R[X]} (hP : P.Monic)
    (hQ : Q.Monic) {m : ℕ} (hm : 1 ≤ m) (hPm : P.natDegree = m) (hQm : Q.natDegree = m)
    (hcoeff : P.coeff (m - 1) = Q.coeff (m - 1)) {i : ℕ} (hi : m - 1 ≤ i) :
    (Q - P).coeff i = 0 := by
  rw [coeff_sub, sub_eq_zero]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact hcoeff.symm
  · have hmi : m ≤ i := Nat.sub_add_cancel hm ▸ Nat.succ_le_of_lt hlt
    rcases eq_or_lt_of_le hmi with rfl | hgt
    · have hQm' : Q.coeff m = 1 := by rw [← hQm, coeff_natDegree, hQ.leadingCoeff]
      rw [hQm', ← hPm, coeff_natDegree, hP.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (hQm.trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt (hPm.trans_lt hgt)]

private lemma coeff_comp_sub_eq_zero_of_monic_of_coeff_pred_eq [NoZeroDivisors R] {P Q V : R[X]}
    (hP : P.Monic) (hQ : Q.Monic) {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hPm : P.natDegree = m)
    (hQm : Q.natDegree = m) (hVd : V.natDegree = d) (hcoeff : P.coeff (m - 1) = Q.coeff (m - 1))
    {k : ℕ} (hk : (m - 1) * d ≤ k) : ((Q - P).comp V).coeff k = 0 := by
  by_cases hQP : Q - P = 0
  · simp [hQP]
  · refine coeff_eq_zero_of_natDegree_lt ?_
    have hlt_deg : (Q - P).natDegree < m - 1 := by
      by_contra! hge
      exact leadingCoeff_ne_zero.mpr hQP
        (coeff_sub_eq_zero_of_monic_of_coeff_pred_eq hP hQ hm hPm hQm hcoeff hge)
    rw [natDegree_comp, hVd]
    have h2 : (Q - P).natDegree * d + 1 * d ≤ (m - 1) * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right d hlt_deg
    omega

/-- Over a characteristic-zero commutative ring $R$ with no zero divisors, if $P, Q \in R[X]$ are
monic polynomials of the same positive degree $m \ge 1$ satisfying
$\mathrm{coeff}(P, m - 1) = \mathrm{coeff}(Q, m - 1)$, and $U, V \in R[X]$ are monic polynomials of
the same positive degree $d \ge 1$ satisfying $P \circ U = Q \circ V$, then $U = V$. -/
theorem eq_of_monic_comp_eq_comp [NoZeroDivisors R] [CharZero R] {P Q U V : R[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hU : U.Monic) (hV : V.Monic) {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hPm : P.natDegree = m) (hQm : Q.natDegree = m)
    (hUd : U.natDegree = d) (hVd : V.natDegree = d)
    (hcoeff : P.coeff (m - 1) = Q.coeff (m - 1)) (hcomp : P.comp U = Q.comp V) : U = V := by
  have h1 := coeff_comp_sub_comp_of_monic_eq_natDegree hU hV hm hd hUd hVd
    (le_rfl : (U - V).natDegree ≤ (U - V).natDegree) hPm.le
  have h2 : P.comp U - P.comp V = (Q - P).comp V := by rw [sub_comp, hcomp]
  have hPm_coeff : P.coeff m = 1 := by rw [← hPm, coeff_natDegree, hP.leadingCoeff]
  rw [h2, coeff_comp_sub_eq_zero_of_monic_of_coeff_pred_eq hP hQ hm hd hPm hQm hVd hcoeff
    (Nat.le_add_right _ _), hPm_coeff, one_mul, coeff_natDegree] at h1
  have hm0 : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact sub_eq_zero.mp (leadingCoeff_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hm0))

end MonicCompositionDifference

section PolynomialCompositionRigidity

variable {K : Type*} [Field K]

/-- Given $B, D \in K[X]$ over a field $K$, `Polynomial.rigidityLinear` constructs the explicit
affine polynomial $(\mathrm{lc}(B) / \mathrm{lc}(D)) X + (\mathrm{coeff}(B, 0) -
(\mathrm{lc}(B) / \mathrm{lc}(D))\, \mathrm{coeff}(D, 0))$ when $B$ and $D$ are nonzero, defaulting
to $X$ if either leading coefficient vanishes so that its natural degree is unconditionally $1$. -/
noncomputable def rigidityLinear (B D : K[X]) : K[X] := by
  classical
  exact if B.leadingCoeff = 0 ∨ D.leadingCoeff = 0 then X
    else C (B.leadingCoeff / D.leadingCoeff) * X +
      C (B.coeff 0 - B.leadingCoeff / D.leadingCoeff * D.coeff 0)

/-- Explicit equational unfolding of `Polynomial.rigidityLinear`. -/
lemma rigidityLinear_def (B D : K[X]) :
    rigidityLinear B D = by
      classical
      exact if B.leadingCoeff = 0 ∨ D.leadingCoeff = 0 then X
        else C (B.leadingCoeff / D.leadingCoeff) * X +
          C (B.coeff 0 - B.leadingCoeff / D.leadingCoeff * D.coeff 0) :=
  rfl

/-- For nonzero polynomials $B, D \in K[X]$ over a field $K$, `Polynomial.rigidityLinear` equals
$C(\mathrm{lc}(B) / \mathrm{lc}(D)) X + C(\mathrm{coeff}(B, 0) -
(\mathrm{lc}(B) / \mathrm{lc}(D))\, \mathrm{coeff}(D, 0))$. -/
theorem rigidityLinear_of_ne_zero {B D : K[X]} (hB : B ≠ 0) (hD : D ≠ 0) :
    rigidityLinear B D =
      C (B.leadingCoeff / D.leadingCoeff) * X +
        C (B.coeff 0 - B.leadingCoeff / D.leadingCoeff * D.coeff 0) := by
  classical
  rw [rigidityLinear_def]
  split_ifs with h
  · rcases h with hB0 | hD0
    · exact False.elim (leadingCoeff_ne_zero.mpr hB hB0)
    · exact False.elim (leadingCoeff_ne_zero.mpr hD hD0)
  · rfl

/-- For any $B, D \in K[X]$ over a field $K$, `Polynomial.rigidityLinear` has natural degree $1$. -/
@[simp, grind =]
theorem natDegree_rigidityLinear (B D : K[X]) : (rigidityLinear B D).natDegree = 1 := by
  classical
  rw [rigidityLinear_def]
  split_ifs with h
  · exact natDegree_X
  · push Not at h
    exact natDegree_C_mul_X_add_C (div_ne_zero h.1 h.2) _

/-- For any $B, D \in K[X]$ over a field $K$, `Polynomial.rigidityLinear` satisfies
`Polynomial.IsLinear`. -/
theorem isLinear_rigidityLinear (B D : K[X]) : (rigidityLinear B D).IsLinear :=
  natDegree_rigidityLinear B D

/-- Over a field $K$ of characteristic zero, if $A, B, P, D \in K[X]$ satisfy
$\mathrm{natDegree}(A) \ge 1$, $\mathrm{natDegree}(B) = \mathrm{natDegree}(D) \ge 1$, and
$A \circ B = P \circ D$, then $B = l \circ D$ for $l = \mathrm{rigidityLinear}(B, D)$. -/
theorem rigidityLinear_comp_eq [CharZero K] {A B P D : K[X]}
    (hA : 1 ≤ A.natDegree) (hD : 1 ≤ D.natDegree)
    (hBD : B.natDegree = D.natDegree) (hcomp : A.comp B = P.comp D) :
    B = (rigidityLinear B D).comp D := by
  have hP : 0 < P.natDegree := by
    have hAP := natDegree_eq_of_comp_eq_comp hD hBD hcomp
    omega
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hD0 : D ≠ 0 := ne_zero_of_natDegree_gt (n := 0) hD
  rw [rigidityLinear_of_ne_zero hB0 hD0, add_comp, mul_comp, C_comp, X_comp, C_comp]
  exact eq_C_mul_add_C_of_comp_eq_comp hP hD hBD.symm hcomp.symm

/-- Over a field $K$ of characteristic zero, if $A, B, P, D \in K[X]$ satisfy
$\mathrm{natDegree}(A) \ge 1$, $\mathrm{natDegree}(B) = \mathrm{natDegree}(D) \ge 1$, and
$A \circ B = P \circ D$, then $A \circ l = P$ for $l = \mathrm{rigidityLinear}(B, D)$. -/
theorem comp_rigidityLinear_eq [CharZero K] {A B P D : K[X]}
    (hA : 1 ≤ A.natDegree) (hD : 1 ≤ D.natDegree)
    (hBD : B.natDegree = D.natDegree) (hcomp : A.comp B = P.comp D) :
    A.comp (rigidityLinear B D) = P :=
  eq_of_comp_eq_of_natDegree_pos hD
    (by rw [comp_assoc, ← rigidityLinear_comp_eq hA hD hBD hcomp, hcomp])

/-- Over a field $K$ of characteristic zero, if $A, B, P, D \in K[X]$ satisfy
$\mathrm{natDegree}(A) \ge 1$, $\mathrm{natDegree}(B) = \mathrm{natDegree}(D) \ge 1$, and
$A \circ B = P \circ D$, then $A = P \circ l^{-1}$ for $l = \mathrm{rigidityLinear}(B, D)$. -/
theorem eq_comp_linearInv_rigidityLinear [CharZero K] {A B P D : K[X]}
    (hA : 1 ≤ A.natDegree) (hD : 1 ≤ D.natDegree)
    (hBD : B.natDegree = D.natDegree) (hcomp : A.comp B = P.comp D) :
    A = P.comp (rigidityLinear B D).linearInv :=
  ((comp_linearInv_eq_iff (natDegree_rigidityLinear B D) A P).mpr
    (comp_rigidityLinear_eq hA hD hBD hcomp).symm).symm

/-- Under the hypotheses of polynomial composition rigidity over a characteristic-zero field $K$,
`Polynomial.rigidityLinear` is the unique polynomial $l \in K[X]$ satisfying $B = l \circ D$. -/
theorem eq_rigidityLinear_of_comp_eq [CharZero K] {A B P D l : K[X]}
    (hA : 1 ≤ A.natDegree) (hD : 1 ≤ D.natDegree)
    (hBD : B.natDegree = D.natDegree) (hcomp : A.comp B = P.comp D) (hl : B = l.comp D) :
    l = rigidityLinear B D :=
  eq_of_comp_eq_of_natDegree_pos hD (hl.symm.trans (rigidityLinear_comp_eq hA hD hBD hcomp))

/-- **Rigidity of Polynomial Decomposition**: over a field $K$ of characteristic zero, if
$A, B, P, D \in K[X]$ satisfy $\mathrm{natDegree}(A) \ge 1$,
$\mathrm{natDegree}(B) = \mathrm{natDegree}(D) \ge 1$, and $A \circ B = P \circ D$, then there
exists a linear polynomial $l \in K[X]$ ($\mathrm{natDegree}(l) = 1$) such that
$A = P \circ l^{-1}$, $B = l \circ D$, and $A \circ l = P$. -/
theorem exists_linear_of_comp_eq_comp [CharZero K] {A B P D : K[X]}
    (hA : 1 ≤ A.natDegree) (hD : 1 ≤ D.natDegree)
    (hBD : B.natDegree = D.natDegree) (hcomp : A.comp B = P.comp D) :
    ∃ l : K[X], l.natDegree = 1 ∧ A = P.comp l.linearInv ∧ B = l.comp D ∧ A.comp l = P :=
  ⟨rigidityLinear B D, natDegree_rigidityLinear B D,
    eq_comp_linearInv_rigidityLinear hA hD hBD hcomp,
    rigidityLinear_comp_eq hA hD hBD hcomp,
    comp_rigidityLinear_eq hA hD hBD hcomp⟩

end PolynomialCompositionRigidity

section GTZDecomposability

variable {K : Type*} [Field K]
variable {L : Type*} [Field L] [Algebra K L]

variable (L) in
/-- Given polynomials $F, G \in K[X]$ over a field $K$ and a polynomial $H \in L[X]$ over an
extension field $L$ of $K$, $(F, G)$ is Ghioca–Tucker–Zieve decomposable with $H$ over $L$ if there
exist $E, a, b, c \in L[X]$ with $\mathrm{natDegree}(a) = \mathrm{natDegree}(b) =
\mathrm{natDegree}(c) = 1$ such that $F_L = (E \circ H) \circ a$ and
$G_L = ((E \circ c) \circ H) \circ b$. -/
def IsGTZDecomposableWith (F G : K[X]) (H : L[X]) : Prop :=
  ∃ E a b c : L[X],
    a.natDegree = 1 ∧ b.natDegree = 1 ∧ c.natDegree = 1 ∧
      F.map (algebraMap K L) = (E.comp H).comp a ∧
      G.map (algebraMap K L) = ((E.comp c).comp H).comp b

variable (L) in
/-- Definitional equality for `Polynomial.IsGTZDecomposableWith`. -/
lemma isGTZDecomposableWith_def (F G : K[X]) (H : L[X]) :
    IsGTZDecomposableWith L F G H =
      (∃ E a b c : L[X],
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ c.natDegree = 1 ∧
          F.map (algebraMap K L) = (E.comp H).comp a ∧
          G.map (algebraMap K L) = ((E.comp c).comp H).comp b) :=
  rfl

variable (L) in
/-- Simp characterization of `Polynomial.IsGTZDecomposableWith`. -/
@[simp, grind =]
theorem isGTZDecomposableWith_iff (F G : K[X]) (H : L[X]) :
    IsGTZDecomposableWith L F G H ↔
      ∃ E a b c : L[X],
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ c.natDegree = 1 ∧
          F.map (algebraMap K L) = (E.comp H).comp a ∧
          G.map (algebraMap K L) = ((E.comp c).comp H).comp b :=
  Iff.rfl

/-- Any pair $(F, G)$ satisfying `Polynomial.IsGTZDecomposableWith` over $L$ with $H$ has equal
natural degrees $\mathrm{natDegree}(F) = \mathrm{natDegree}(G)$. -/
theorem IsGTZDecomposableWith.natDegree_eq {F G : K[X]} {H : L[X]}
    (h : IsGTZDecomposableWith L F G H) : F.natDegree = G.natDegree := by
  rcases h with ⟨E, a, b, c, ha, hb, hc, hF, hG⟩
  have hinj := RingHom.injective (algebraMap K L)
  rw [natDegree_eq_mul_of_map_eq_comp_comp hinj ha hF,
    natDegree_eq_mul_of_map_eq_comp_comp hinj hb hG, natDegree_comp, hc, mul_one]

variable (L) in
/-- The quartic polynomial pair $((X + 1)^4, ((X - 1)^2 + 1)^2)$ over $K$ is Ghioca–Tucker–Zieve
decomposable over $L$ with nonlinear inner polynomial $H = X^2$, outer polynomial $E = X^2$, and
affine shifts $a = X + 1$, $b = X - 1$, $c = X + 1$. -/
theorem isGTZDecomposableWith_X_add_one_pow_four :
    IsGTZDecomposableWith L ((X + 1 : K[X]) ^ 4) (((X - 1 : K[X]) ^ 2 + 1) ^ 2) (X ^ 2 : L[X]) := by
  refine ⟨X ^ 2, X + 1, X - 1, X + 1, natDegree_X_add_C 1, natDegree_X_sub_C 1,
    natDegree_X_add_C 1, ?_, ?_⟩
  · simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      pow_comp, X_comp]
    ring
  · simp

variable (K L) in
/-- Over any field extension $L / K$, there exist polynomials $F, G \in K[X]$ and a nonlinear
polynomial $H \in L[X]$ ($\mathrm{natDegree}(H) \ge 2$) such that $(F, G)$ satisfies
`Polynomial.IsGTZDecomposableWith` with $H$ over $L$. -/
theorem exists_isGTZDecomposableWith :
    ∃ (F G : K[X]) (H : L[X]), 2 ≤ H.natDegree ∧ IsGTZDecomposableWith L F G H :=
  ⟨(X + 1) ^ 4, ((X - 1) ^ 2 + 1) ^ 2, X ^ 2, by simp, isGTZDecomposableWith_X_add_one_pow_four L⟩

variable (L) in
/-- Over any field extension $L / K$, the nonlinear polynomial pair $(X^2, X^3)$ is not
Ghioca–Tucker–Zieve decomposable with $H = X^2$. -/
theorem not_isGTZDecomposableWith_X_sq_X_cube :
    ¬ IsGTZDecomposableWith L (X ^ 2 : K[X]) (X ^ 3 : K[X]) (X ^ 2 : L[X]) := by
  intro h
  have hdeg := h.natDegree_eq
  simp at hdeg

variable (K L) in
/-- Over any field extension $L / K$, there exist nonlinear polynomials $F, G \in K[X]$ and
$H \in L[X]$ (each of natural degree at least $2$) such that $(F, G)$ does not satisfy
`Polynomial.IsGTZDecomposableWith` with $H$ over $L$. -/
theorem exists_not_isGTZDecomposableWith :
    ∃ (F G : K[X]) (H : L[X]),
      2 ≤ F.natDegree ∧ 2 ≤ G.natDegree ∧ 2 ≤ H.natDegree ∧ ¬ IsGTZDecomposableWith L F G H :=
  ⟨X ^ 2, X ^ 3, X ^ 2, by simp, by simp, by simp, not_isGTZDecomposableWith_X_sq_X_cube L⟩

/-- Symmetry of `Polynomial.IsGTZDecomposableWith`: if $(F, G)$ is decomposable with $H$ over $L$,
then $(G, F)$ is also decomposable with $H$ over $L$ via `Polynomial.linearInv`. -/
theorem IsGTZDecomposableWith.symm {F G : K[X]} {H : L[X]}
    (h : IsGTZDecomposableWith L F G H) : IsGTZDecomposableWith L G F H := by
  rcases h with ⟨E, a, b, c, ha, hb, hc, hF, hG⟩
  refine ⟨E.comp c, b, a, c.linearInv, hb, ha, natDegree_linearInv hc, hG, ?_⟩
  rw [comp_assoc E c c.linearInv, comp_linearInv hc, comp_X, hF]

/-- Left-composition invariance of `Polynomial.IsGTZDecomposableWith`: if $(F, G)$ is decomposable
with $H_1$ over $L$ and $H_1 = l \circ H_2$ for a linear polynomial $l \in L[X]$, then $(F, G)$ is
decomposable with $H_2$ over $L$. -/
theorem IsGTZDecomposableWith.of_comp_linear {F G : K[X]} {H₁ H₂ l : L[X]}
    (h : IsGTZDecomposableWith L F G H₁) (hl : l.IsLinear) (hH : H₁ = l.comp H₂) :
    IsGTZDecomposableWith L F G H₂ := by
  rcases h with ⟨E, a, b, c, ha, hb, hc, hF, hG⟩
  have hc' : ((l.linearInv.comp c).comp l).IsLinear := (hl.linearInv.comp hc).comp hl
  refine ⟨E.comp l, a, b, (l.linearInv.comp c).comp l, ha, hb, hc', ?_, ?_⟩
  · rw [comp_assoc E l H₂, ← hH, hF]
  · have hEc : (E.comp l).comp ((l.linearInv.comp c).comp l) = (E.comp c).comp l := by
      rw [← comp_assoc (E.comp l) (l.linearInv.comp c) l, comp_assoc E l (l.linearInv.comp c),
        ← comp_assoc l l.linearInv c, comp_linearInv hl, X_comp]
    rw [hEc, comp_assoc (E.comp c) l H₂, ← hH, hG]

/-- Over a characteristic-zero extension field $L / K$, if $(F, G)$ is decomposable with $H_1$ over
$L$, $\mathrm{natDegree}(F) \ge 1$, $\mathrm{natDegree}(H_1) = \mathrm{natDegree}(H_2)$, and
$P \circ H_1 = Q \circ H_2$ with $\mathrm{natDegree}(P) \ge 1$, then $(F, G)$ is decomposable with
$H_2$ over $L$. -/
theorem IsGTZDecomposableWith.of_comp_eq_comp [CharZero L] {F G : K[X]} {H₁ H₂ P Q : L[X]}
    (h : IsGTZDecomposableWith L F G H₁) (hFdeg : 1 ≤ F.natDegree) (hP : 1 ≤ P.natDegree)
    (hHdeg : H₁.natDegree = H₂.natDegree) (hcomp : P.comp H₁ = Q.comp H₂) :
    IsGTZDecomposableWith L F G H₂ := by
  rcases h with ⟨E, a, b, c, ha, hb, hc, hF, hG⟩
  have hH₁ : 1 ≤ H₁.natDegree :=
    one_le_natDegree_right_of_map_eq_comp_comp (RingHom.injective (algebraMap K L)) hFdeg ha hF
  have hH₂ : 1 ≤ H₂.natDegree := hHdeg ▸ hH₁
  exact IsGTZDecomposableWith.of_comp_linear ⟨E, a, b, c, ha, hb, hc, hF, hG⟩
    (isLinear_rigidityLinear H₁ H₂)
    (rigidityLinear_comp_eq hP hH₂ hHdeg hcomp)

/-- **Algebraic Ghioca–Tucker–Zieve Composition Rigidity Reduction**: over a characteristic-zero
extension field $L / K$, if $F, G \in K[X]$ satisfy $\mathrm{natDegree}(F) \ge 1$, have
decompositions $F_L = (E_1 \circ H) \circ a$ and $G_L = (E_2 \circ H) \circ b$ with
$\mathrm{natDegree}(a) = \mathrm{natDegree}(b) = 1$, and share a common right-composite
$F_L \circ u = G_L \circ v$ for $u, v \in L[X]$ of equal positive degree, then $(F, G)$ satisfies
`Polynomial.IsGTZDecomposableWith` with $H$ over $L$ via `Polynomial.rigidityLinear` applied to
$((H \circ a) \circ u, (H \circ b) \circ v)$. -/
theorem isGTZDecomposableWith_of_map_comp_eq [CharZero L] {F G : K[X]}
    {E₁ E₂ H a b u v : L[X]} (hFdeg : 1 ≤ F.natDegree)
    (ha : a.natDegree = 1) (hb : b.natDegree = 1)
    (hu : 1 ≤ u.natDegree) (huv : u.natDegree = v.natDegree)
    (hF : F.map (algebraMap K L) = (E₁.comp H).comp a)
    (hG : G.map (algebraMap K L) = (E₂.comp H).comp b)
    (hFG : (F.map (algebraMap K L)).comp u = (G.map (algebraMap K L)).comp v) :
    IsGTZDecomposableWith L F G H := by
  have hinj := RingHom.injective (algebraMap K L)
  have hE₁ : 1 ≤ E₁.natDegree := one_le_natDegree_left_of_map_eq_comp_comp hinj hFdeg ha hF
  have hH : 1 ≤ H.natDegree := one_le_natDegree_right_of_map_eq_comp_comp hinj hFdeg ha hF
  let B : L[X] := (H.comp a).comp u
  let D : L[X] := (H.comp b).comp v
  have hBdeg : B.natDegree = H.natDegree * u.natDegree := by
    simp only [B, natDegree_comp, ha, mul_one]
  have hDdeg : D.natDegree = H.natDegree * v.natDegree := by
    simp only [D, natDegree_comp, hb, mul_one]
  have hBD : B.natDegree = D.natDegree := by rw [hBdeg, hDdeg, huv]
  have hB : 1 ≤ B.natDegree := by
    rw [hBdeg]
    exact Nat.mul_le_mul hH hu
  have hD : 1 ≤ D.natDegree := hBD ▸ hB
  have hcomp : E₁.comp B = E₂.comp D := by
    simpa only [B, D, hF, hG, comp_assoc] using hFG
  refine ⟨E₁, a, b, rigidityLinear B D, ha, hb, natDegree_rigidityLinear B D, hF, ?_⟩
  rw [comp_rigidityLinear_eq hE₁ hD hBD hcomp, hG]

/-- Two-sided composition-rigidity reduction for `Polynomial.IsGTZDecomposableWith`: over a
characteristic-zero extension field $L / K$, if $F_L = (E_1 \circ H_1) \circ a$ and
$G_L = (E_2 \circ H_2) \circ b$ with $\mathrm{natDegree}(F) \ge 1$,
$\mathrm{natDegree}(a) = \mathrm{natDegree}(b) = 1$,
$\mathrm{natDegree}(H_1) = \mathrm{natDegree}(H_2)$, $P \circ H_1 = Q \circ H_2$ with
$\mathrm{natDegree}(P) \ge 1$, and $F_L \circ u = G_L \circ v$ for equal-degree nonconstant
$u, v \in L[X]$, then $(F, G)$ satisfies `Polynomial.IsGTZDecomposableWith` with $H_2$ over $L$. -/
theorem isGTZDecomposableWith_of_map_comp_eq_of_inner_comp_eq [CharZero L] {F G : K[X]}
    {E₁ E₂ H₁ H₂ P Q a b u v : L[X]} (hFdeg : 1 ≤ F.natDegree)
    (ha : a.natDegree = 1) (hb : b.natDegree = 1) (hP : 1 ≤ P.natDegree)
    (hHdeg : H₁.natDegree = H₂.natDegree) (hPQ : P.comp H₁ = Q.comp H₂)
    (hu : 1 ≤ u.natDegree) (huv : u.natDegree = v.natDegree)
    (hF : F.map (algebraMap K L) = (E₁.comp H₁).comp a)
    (hG : G.map (algebraMap K L) = (E₂.comp H₂).comp b)
    (hFG : (F.map (algebraMap K L)).comp u = (G.map (algebraMap K L)).comp v) :
    IsGTZDecomposableWith L F G H₂ := by
  have hinj := RingHom.injective (algebraMap K L)
  have hH₁ : 1 ≤ H₁.natDegree := one_le_natDegree_right_of_map_eq_comp_comp hinj hFdeg ha hF
  have hH₂ : 1 ≤ H₂.natDegree := hHdeg ▸ hH₁
  have hH₁_eq : H₁ = (rigidityLinear H₁ H₂).comp H₂ :=
    rigidityLinear_comp_eq hP hH₂ hHdeg hPQ
  have hF' : F.map (algebraMap K L) = ((E₁.comp (rigidityLinear H₁ H₂)).comp H₂).comp a := by
    rw [comp_assoc E₁ _ H₂, ← hH₁_eq, hF]
  exact isGTZDecomposableWith_of_map_comp_eq hFdeg ha hb hu huv hF' hG hFG

end GTZDecomposability

section GTZEval

variable {K : Type*} [Field K]

/-- Given a Ghioca–Tucker–Zieve decomposition $F = (E \circ H) \circ a$ and
$G = ((E \circ c) \circ H) \circ b$ over a field $K$ with linear $a, b \in K[X]$, any parameters
$t_1, t_2 \in K$ satisfying $H(t_1) = c(H(t_2))$ yield solutions $x = a^{-1}(t_1)$ and
$y = b^{-1}(t_2)$ to $F(x) = G(y)$. -/
theorem eval_linearInv_eq_of_comp_eq {F G E H a b c : K[X]}
    (ha : a.natDegree = 1) (hb : b.natDegree = 1)
    (hF : F = (E.comp H).comp a) (hG : G = ((E.comp c).comp H).comp b)
    {t₁ t₂ : K} (ht : H.eval t₁ = c.eval (H.eval t₂)) :
    F.eval (a.linearInv.eval t₁) = G.eval (b.linearInv.eval t₂) := by
  rw [hF, hG, eval_comp, eval_eval_linearInv ha, eval_comp, eval_comp, eval_eval_linearInv hb,
    eval_comp, eval_comp, ht]

end GTZEval

end Polynomial
