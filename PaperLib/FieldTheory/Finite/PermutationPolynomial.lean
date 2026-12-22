module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.Polynomial.Quotient

import Mathlib.Data.List.TFAE
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.PowerSums
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Permutation Polynomials, Hermite's Criterion, and Dickson's Theorem

This module develops the algebraic and arithmetic theory of univariate permutation polynomials over
general semirings, rings, and finite fields:

1. **Permutation polynomials and structural closure (`Polynomial.IsPermutation`)**: bijectivity of
   polynomial evaluation $x \mapsto f(x)$, bundled self-equivalences `IsPermutation.toEquiv`,
   closure under composition and affine scaling/translation, impossibility for constants over
   nontrivial semirings, separation witnesses over `ℤ`, and injectivity/surjectivity equivalences
   over finite carriers.
2. **Function quotient algebra and Euclidean remainder sums**: equivalence of pointwise equality on
   a finite field $K$ ($|K| = q$), divisibility by $X^q - X$, and equality of monic Euclidean
   remainders modulo $X^q - X$; the explicit $K$-algebra isomorphism
   `FiniteField.quotientXPowCardSubXAlgEquiv : (K[X] ⧸ Ideal.span {X ^ q - X}) ≃ₐ[K] (K → K)`
   with explicit Lagrange-interpolation inverse; and the power-sum remainder formula
   $\sum_{x \in K} g(x) = -\mathrm{coeff}_{q - 1}(g \bmod (X^q - X))$.
3. **The Hermite–Dickson criterion**: full three-way equivalence (`List.TFAE` and pairwise `↔`
   characterizations) between permutation polynomials over $K$, vanishing of power sums
   $\sum_{x \in K} f(x)^t = 0$ ($1 \le t \le q - 2$) with $\sum_{x \in K} f(x)^{q - 1} = -1$, and
   uniqueness of the root of $f$ in $K$ paired with degree drop
   $\mathrm{natDegree}(f^t \bmod (X^q - X)) \le q - 2$ for $1 \le t \le q - 2$ coprime to
   $p = \mathrm{char}(K)$.
4. **Monomial criterion and Dickson's permutation theorem**: characterization of monomial
   permutation polynomials $X^n$ ($n > 0$) by $\gcd(n, q - 1) = 1$, and Dickson's theorem that for
   $n > 0$ and $a \neq 0$ in $K$, the first-kind Dickson polynomial $D_n(X, a)$ permutes $K$ if and
   only if $\gcd(n, q^2 - 1) = 1$.

## Main declarations

- `Polynomial.IsPermutation`, `Polynomial.IsPermutation.toEquiv`,
  `Polynomial.isPermutation_X`, `IsUnit.isPermutation_C_mul_X`,
  `IsUnit.isPermutation_C_mul_X_add_C`, `Polynomial.not_isPermutation_C`,
  `Polynomial.IsPermutation.comp`, `Polynomial.isPermutation_iff_injective`,
  `Polynomial.isPermutation_iff_surjective`: permutation polynomial predicate, bundled equivalence,
  closure laws, and finite-carrier characterizations.
- `FiniteField.eval_eq_iff_X_pow_card_sub_X_dvd`, `FiniteField.eval_eq_iff_modByMonic_eq`,
  `FiniteField.evalPolyAlgHom`, `FiniteField.quotientXPowCardSubXAlgEquiv`,
  `FiniteField.sum_eval_eq_neg_coeff_modByMonic`,
  `FiniteField.sum_eval_eq_zero_iff_natDegree_modByMonic_le`: polynomial evaluation modulo
  $X^q - X$, function-algebra isomorphism, and remainder sum identities.
- `FiniteField.isPermutation_iff_sum_eval_pow`,
  `FiniteField.isPermutation_iff_unique_root_and_natDegree_modByMonic_le`,
  `FiniteField.isPermutation_iff_unique_root_and_natDegree_modByMonic_le_ringChar`,
  `FiniteField.hermite_dickson_tfae`: Hermite–Dickson permutation criteria.
- `FiniteField.isPermutation_X_pow_iff`, `FiniteField.not_isPermutation_X_pow_zero`,
  `FiniteField.isPermutation_dickson_one_iff`: monomial criterion and Dickson's permutation theorem.
-/

@[expose] public section

open Finset Polynomial

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- A univariate polynomial $f \in R[X]$ over a semiring $R$ is a *permutation polynomial* if its
evaluation map $x \mapsto f(x)$ is a bijection $R \to R$. -/
def IsPermutation (f : R[X]) : Prop :=
  Function.Bijective fun x : R ↦ f.eval x

/-- Definitional unfolding of `Polynomial.IsPermutation`. -/
theorem isPermutation_def (f : R[X]) :
    f.IsPermutation = Function.Bijective (fun x : R ↦ f.eval x) :=
  rfl

/-- Equivalence characterization of `Polynomial.IsPermutation`. -/
@[grind =]
theorem isPermutation_iff {f : R[X]} :
    f.IsPermutation ↔ Function.Bijective (fun x : R ↦ f.eval x) :=
  Iff.rfl

/-- The self-equivalence $R \simeq R$ induced by evaluating a permutation polynomial $f \in R[X]$.
-/
noncomputable def IsPermutation.toEquiv {f : R[X]} (hf : f.IsPermutation) : R ≃ R :=
  Equiv.ofBijective (fun x : R ↦ f.eval x) hf

/-- Definitional unfolding of `Polynomial.IsPermutation.toEquiv`. -/
theorem IsPermutation.toEquiv_def {f : R[X]} (hf : f.IsPermutation) :
    hf.toEquiv = Equiv.ofBijective (fun x : R ↦ f.eval x) hf :=
  rfl

/-- Applying `Polynomial.IsPermutation.toEquiv` evaluates $f$ at $x$. -/
@[simp, grind =]
theorem IsPermutation.toEquiv_apply {f : R[X]} (hf : f.IsPermutation) (x : R) :
    hf.toEquiv x = f.eval x :=
  rfl

/-- Evaluating $f$ at `hf.toEquiv.symm y` recovers $y$. -/
@[simp]
theorem IsPermutation.eval_toEquiv_symm {f : R[X]} (hf : f.IsPermutation) (y : R) :
    f.eval (hf.toEquiv.symm y) = y :=
  hf.toEquiv.apply_symm_apply y

/-- Applying `hf.toEquiv.symm` to `f.eval x` recovers $x$. -/
@[simp]
theorem IsPermutation.toEquiv_symm_eval {f : R[X]} (hf : f.IsPermutation) (x : R) :
    hf.toEquiv.symm (f.eval x) = x :=
  hf.toEquiv.symm_apply_apply x

/-- Over any semiring $R$, the indeterminate $X \in R[X]$ is a permutation polynomial. -/
@[simp]
theorem isPermutation_X : (X : R[X]).IsPermutation := by
  rw [isPermutation_iff]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ x, fun x ↦ eval_X, fun x ↦ eval_X⟩

/-- Over any semiring $R$, scaling $X$ by a unit $a \in R^\times$ yields a permutation polynomial
$a X \in R[X]$. -/
theorem _root_.IsUnit.isPermutation_C_mul_X {a : R} (ha : IsUnit a) :
    (C a * X : R[X]).IsPermutation := by
  rcases ha with ⟨u, rfl⟩
  rw [isPermutation_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ (↑u⁻¹ : R) * y, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp [← mul_assoc]
  · simp [← mul_assoc]

/-- Over a nontrivial semiring $R$, no constant polynomial $C(c) \in R[X]$ is a permutation
polynomial. -/
theorem not_isPermutation_C [Nontrivial R] (c : R) : ¬ (C c : R[X]).IsPermutation := by
  intro hc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne R
  apply hxy
  apply hc.1
  simp

/-- Over any finite semiring $R$, $f \in R[X]$ is a permutation polynomial if and only if
$x \mapsto f(x)$ is injective. -/
theorem isPermutation_iff_injective [Finite R] {f : R[X]} :
    f.IsPermutation ↔ Function.Injective (fun x : R ↦ f.eval x) :=
  ⟨fun h ↦ h.1, Finite.injective_iff_bijective.mp⟩

/-- Over any finite semiring $R$, $f \in R[X]$ is a permutation polynomial if and only if
$x \mapsto f(x)$ is surjective. -/
theorem isPermutation_iff_surjective [Finite R] {f : R[X]} :
    f.IsPermutation ↔ Function.Surjective (fun x : R ↦ f.eval x) :=
  ⟨fun h ↦ h.2, Finite.surjective_iff_bijective.mp⟩

end Semiring

section Ring

/-- Over any ring $R$, every affine polynomial $a X + b \in R[X]$ with $a \in R^\times$ is a
permutation polynomial. -/
theorem _root_.IsUnit.isPermutation_C_mul_X_add_C {R : Type*} [Ring R] {a : R}
    (ha : IsUnit a) (b : R) : (C a * X + C b : R[X]).IsPermutation := by
  rcases ha with ⟨u, rfl⟩
  rw [isPermutation_iff]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ (↑u⁻¹ : R) * (y - b), fun x ↦ ?_, fun y ↦ ?_⟩
  · simp [← mul_assoc]
  · simp [← mul_assoc]

/-- Concrete negative witness on `ℤ`: the quadratic monomial $X^2 \in \mathbb{Z}[X]$ is not a
permutation polynomial since $(-1)^2 = 1^2$. -/
theorem not_isPermutation_X_sq_int : ¬ (X ^ 2 : ℤ[X]).IsPermutation := by
  intro h
  have heq : (X ^ 2 : ℤ[X]).eval (-1) = (X ^ 2 : ℤ[X]).eval 1 := by norm_num
  have h1 : (-1 : ℤ) = 1 := h.1 heq
  omega

end Ring

section CommSemiring

/-- Over any commutative semiring $R$, the composition of two permutation polynomials is a
permutation polynomial. -/
theorem IsPermutation.comp {R : Type*} [CommSemiring R] {f g : R[X]}
    (hf : f.IsPermutation) (hg : g.IsPermutation) : (f.comp g).IsPermutation := by
  rw [isPermutation_iff]
  have hfn : (fun x : R ↦ (f.comp g).eval x) = (fun y : R ↦ f.eval y) ∘ (fun x : R ↦ g.eval x) := by
    ext x
    simp [eval_comp]
  rw [hfn]
  exact Function.Bijective.comp hf hg

/-- Transporting `Polynomial.IsPermutation` across a ring isomorphism $e : R \simeq+* S$. -/
theorem isPermutation_map_iff_of_ringEquiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {f : R[X]} :
    (f.map (e : R →+* S)).IsPermutation ↔ f.IsPermutation := by
  have heval : ∀ x : R, (f.map (e : R →+* S)).eval (e x) = e (f.eval x) := fun x ↦ by
    rw [eval_map, eval_eq_sum_range, eval₂_eq_sum_range, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow]
    rfl
  rw [isPermutation_iff, isPermutation_iff]
  refine ⟨fun hS ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩, fun hR ↦ ⟨fun s₁ s₂ hs ↦ ?_, fun t ↦ ?_⟩⟩
  · apply e.injective
    apply hS.1
    change (f.map (e : R →+* S)).eval (e x₁) = (f.map (e : R →+* S)).eval (e x₂)
    have hx' : f.eval x₁ = f.eval x₂ := hx
    rw [heval, heval, hx']
  · obtain ⟨s, hs⟩ := hS.2 (e y)
    have hs' : (f.map (e : R →+* S)).eval s = e y := hs
    refine ⟨e.symm s, e.injective ?_⟩
    change e (f.eval (e.symm s)) = e y
    rw [← heval, e.apply_symm_apply, hs']
  · obtain ⟨x₁, rfl⟩ := e.surjective s₁
    obtain ⟨x₂, rfl⟩ := e.surjective s₂
    have hs' : (f.map (e : R →+* S)).eval (e x₁) = (f.map (e : R →+* S)).eval (e x₂) := hs
    rw [heval, heval] at hs'
    exact congrArg e (hR.1 (e.injective hs'))
  · obtain ⟨x, hx⟩ := hR.2 (e.symm t)
    have hx' : f.eval x = e.symm t := hx
    refine ⟨e x, ?_⟩
    change (f.map (e : R →+* S)).eval (e x) = t
    rw [heval, hx', e.apply_symm_apply]

end CommSemiring

end Polynomial

namespace FiniteField

section EvalPolyAlgHom

/-- The $K$-algebra homomorphism $K[X] \to (K \to K)$ sending a polynomial $f$ to its evaluation
function $x \mapsto f(x)$. -/
noncomputable def evalPolyAlgHom (K : Type*) [CommSemiring K] : K[X] →ₐ[K] K → K :=
  AlgHom.pi fun x : K ↦ aeval x

/-- Definitional unfolding of `FiniteField.evalPolyAlgHom`. -/
theorem evalPolyAlgHom_def (K : Type*) [CommSemiring K] :
    evalPolyAlgHom K = AlgHom.pi (fun x : K ↦ aeval x) :=
  rfl

/-- Applying `FiniteField.evalPolyAlgHom` evaluates $f$ at $x$. -/
@[simp, grind =]
theorem evalPolyAlgHom_apply {K : Type*} [CommSemiring K] (f : K[X]) (x : K) :
    evalPolyAlgHom K f x = f.eval x := by
  simp [evalPolyAlgHom, aeval_def]

end EvalPolyAlgHom

section QuotientAndRemainder

variable {K : Type*} [Field K] [Fintype K]

private lemma monic_X_pow_card_sub_X : (X ^ Fintype.card K - X : K[X]).Monic :=
  monic_X_pow_sub (by simp [Fintype.one_lt_card])

private lemma X_pow_card_sub_X_ne_one : (X ^ Fintype.card K - X : K[X]) ≠ 1 := by
  intro h
  have hdeg := congrArg natDegree h
  rw [natDegree_X_pow_sub_X Fintype.one_lt_card, natDegree_one] at hdeg
  have hlt : 1 < Fintype.card K := Fintype.one_lt_card
  omega

private lemma eval_X_pow_card_sub_X (x : K) :
    (X ^ Fintype.card K - X : K[X]).eval x = 0 := by
  simp [FiniteField.pow_card]

private lemma eval_modByMonic_X_pow_card_sub_X (g : K[X]) (x : K) :
    (g %ₘ (X ^ Fintype.card K - X)).eval x = g.eval x := by
  have h := congrArg (eval x) (modByMonic_add_div g (X ^ Fintype.card K - X))
  simpa [eval_X_pow_card_sub_X x] using h

/-- Over a finite field $K$ of cardinality $q$, $X^q - X$ divides $h \in K[X]$ if and only if
$h(x) = 0$ for every $x \in K$. -/
theorem X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero {h : K[X]} :
    (X ^ Fintype.card K - X : K[X]) ∣ h ↔ ∀ x : K, h.eval x = 0 := by
  refine ⟨fun ⟨u, hu⟩ x ↦ by simp [hu, eval_X_pow_card_sub_X x], fun heval ↦ ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd monic_X_pow_card_sub_X]
  have hdeg : (h %ₘ (X ^ Fintype.card K - X)).degree < #(univ : Finset K) := by
    simpa [degree_X_pow_sub_X Fintype.one_lt_card] using
      degree_modByMonic_lt h monic_X_pow_card_sub_X
  exact eq_zero_of_degree_lt_of_eval_finset_eq_zero univ hdeg fun x _ ↦ by
    rw [eval_modByMonic_X_pow_card_sub_X, heval x]

/-- Two polynomials over a finite field $K$ induce the same function $K \to K$ if and only if their
difference is divisible by $X^{|K|} - X$. -/
theorem eval_eq_iff_X_pow_card_sub_X_dvd {f g : K[X]} :
    (∀ x : K, f.eval x = g.eval x) ↔ (X ^ Fintype.card K - X : K[X]) ∣ f - g := by
  rw [X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero]
  simp [sub_eq_zero]

/-- Two polynomials over a finite field $K$ induce the same function $K \to K$ if and only if they
have the same monic Euclidean remainder modulo $X^{|K|} - X$. -/
theorem eval_eq_iff_modByMonic_eq {f g : K[X]} :
    (∀ x : K, f.eval x = g.eval x) ↔
      f %ₘ (X ^ Fintype.card K - X) = g %ₘ (X ^ Fintype.card K - X) := by
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hdvd : (X ^ Fintype.card K - X : K[X]) ∣
        f %ₘ (X ^ Fintype.card K - X) - g %ₘ (X ^ Fintype.card K - X) := by
      rw [X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero]
      intro x
      simp [eval_modByMonic_X_pow_card_sub_X, h x]
    have hzero : (f %ₘ (X ^ Fintype.card K - X) - g %ₘ (X ^ Fintype.card K - X)) %ₘ
        (X ^ Fintype.card K - X) = 0 :=
      (modByMonic_eq_zero_iff_dvd monic_X_pow_card_sub_X).mpr hdvd
    have hlt : (f %ₘ (X ^ Fintype.card K - X) - g %ₘ (X ^ Fintype.card K - X)).degree <
        (X ^ Fintype.card K - X : K[X]).degree :=
      (degree_sub_le _ _).trans_lt (max_lt
        (degree_modByMonic_lt f monic_X_pow_card_sub_X)
        (degree_modByMonic_lt g monic_X_pow_card_sub_X))
    rw [(modByMonic_eq_self_iff monic_X_pow_card_sub_X).mpr hlt] at hzero
    exact sub_eq_zero.mp hzero
  · rw [← eval_modByMonic_X_pow_card_sub_X f x, h, eval_modByMonic_X_pow_card_sub_X g x]

/-- Three-way equivalence of pointwise equality on $K$, divisibility of $f - g$ by $X^{|K|} - X$,
and equality of Euclidean remainders modulo $X^{|K|} - X$. -/
theorem eval_eq_tfae (f g : K[X]) :
    List.TFAE
      [∀ x : K, f.eval x = g.eval x,
       (X ^ Fintype.card K - X : K[X]) ∣ f - g,
       f %ₘ (X ^ Fintype.card K - X) = g %ₘ (X ^ Fintype.card K - X)] := by
  tfae_have 1 ↔ 2 := eval_eq_iff_X_pow_card_sub_X_dvd
  tfae_have 1 ↔ 3 := eval_eq_iff_modByMonic_eq
  tfae_finish

/-- Over a finite field $K$, the kernel of `FiniteField.evalPolyAlgHom K` is generated by
$X^{|K|} - X$. -/
@[simp]
theorem ker_evalPolyAlgHom :
    RingHom.ker (evalPolyAlgHom K).toRingHom =
      Ideal.span ({X ^ Fintype.card K - X} : Set K[X]) := by
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, funext_iff,
    evalPolyAlgHom_apply, Pi.zero_apply, Ideal.mem_span_singleton,
    X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero]

variable (K) in
/-- The canonical $K$-algebra isomorphism $K[X] / (X^{|K|} - X) \simeq_K (K \to K)$ induced by
polynomial evaluation, with explicit inverse given by Lagrange interpolation over $K$. -/
noncomputable def quotientXPowCardSubXAlgEquiv :
    (K[X] ⧸ Ideal.span ({X ^ Fintype.card K - X} : Set K[X])) ≃ₐ[K] (K → K) := by
  classical
  let φ : (K[X] ⧸ Ideal.span ({X ^ Fintype.card K - X} : Set K[X])) →ₐ[K] (K → K) :=
    Ideal.Quotient.liftₐ (Ideal.span ({X ^ Fintype.card K - X} : Set K[X])) (evalPolyAlgHom K)
      (fun f hf ↦ by rwa [← ker_evalPolyAlgHom] at hf)
  refine AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap
      φ.toLinearMap
      ((Ideal.Quotient.mkₐ K (Ideal.span ({X ^ Fintype.card K - X} : Set K[X]))).toLinearMap.comp
        (Lagrange.interpolate univ id))
      (LinearMap.ext fun r ↦ funext fun x ↦
        Lagrange.eval_interpolate_at_node r Function.injective_id.injOn (mem_univ x))
      (LinearMap.ext fun q ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk _ (Lagrange.interpolate univ id (evalPolyAlgHom K f)) =
          Ideal.Quotient.mk _ f
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton,
          X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero]
        intro x
        rw [eval_sub, sub_eq_zero, ← evalPolyAlgHom_apply f x]
        exact Lagrange.eval_interpolate_at_node (evalPolyAlgHom K f) Function.injective_id.injOn
          (mem_univ x)))
    (map_mul φ)

/-- Forward evaluation of `FiniteField.quotientXPowCardSubXAlgEquiv` on a residue class evaluates
the representative polynomial at $x$. -/
@[simp, grind =]
theorem quotientXPowCardSubXAlgEquiv_apply_mk (f : K[X]) (x : K) :
    quotientXPowCardSubXAlgEquiv K
      (Ideal.Quotient.mk (Ideal.span ({X ^ Fintype.card K - X} : Set K[X])) f) x = f.eval x := by
  change evalPolyAlgHom K f x = f.eval x
  exact evalPolyAlgHom_apply f x

/-- The inverse of `FiniteField.quotientXPowCardSubXAlgEquiv` maps $r : K \to K$ to the residue
class of its Lagrange interpolant over $K$. -/
theorem quotientXPowCardSubXAlgEquiv_symm_apply [DecidableEq K] (r : K → K) :
    (quotientXPowCardSubXAlgEquiv K).symm r =
      Ideal.Quotient.mk (Ideal.span ({X ^ Fintype.card K - X} : Set K[X]))
        (Lagrange.interpolate univ id r) := by
  apply (quotientXPowCardSubXAlgEquiv K).injective
  rw [AlgEquiv.apply_symm_apply]
  ext x
  rw [quotientXPowCardSubXAlgEquiv_apply_mk]
  exact (Lagrange.eval_interpolate_at_node r Function.injective_id.injOn (mem_univ x)).symm

/-- For every polynomial $g \in K[X]$ over a finite field $K$ of cardinality $q$, the sum of its
values over $K$ equals the negative of the $(q - 1)$-st coefficient of its Euclidean remainder
modulo $X^q - X$. -/
theorem sum_eval_eq_neg_coeff_modByMonic (g : K[X]) :
    ∑ x : K, g.eval x = -(g %ₘ (X ^ Fintype.card K - X)).coeff (Fintype.card K - 1) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hrdeg : (g %ₘ (X ^ Fintype.card K - X)).natDegree < Fintype.card K := by
    simpa [natDegree_X_pow_sub_X hq] using
      natDegree_modByMonic_lt g monic_X_pow_card_sub_X X_pow_card_sub_X_ne_one
  have hsum_eq : ∑ x : K, g.eval x = ∑ x : K, (g %ₘ (X ^ Fintype.card K - X)).eval x :=
    sum_congr rfl fun x _ ↦ (eval_modByMonic_X_pow_card_sub_X g x).symm
  rw [hsum_eq]
  have hexpand : ∀ x : K, (g %ₘ (X ^ Fintype.card K - X)).eval x =
      ∑ j ∈ range (Fintype.card K), (g %ₘ (X ^ Fintype.card K - X)).coeff j * x ^ j := fun x ↦ by
    rw [eval_eq_sum_range' hrdeg]
  simp_rw [hexpand]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hmem : Fintype.card K - 1 ∈ range (Fintype.card K) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem (Fintype.card K - 1) hmem]
  · rw [TauCeti.FiniteField.sum_pow_of_lt (by omega), ite_eq_left rfl, mul_neg_one]
  · intro j hj hjne
    have hjlt : j < Fintype.card K - 1 := by
      rw [mem_range] at hj
      omega
    rw [FiniteField.sum_pow_lt_card_sub_one K j hjlt, mul_zero]

/-- For every $g \in K[X]$ over a finite field $K$ of cardinality $q$, $\sum_{x \in K} g(x) = 0$ if
and only if the Euclidean remainder $g \bmod (X^q - X)$ has natural degree at most $q - 2$. -/
theorem sum_eval_eq_zero_iff_natDegree_modByMonic_le (g : K[X]) :
    ∑ x : K, g.eval x = 0 ↔
      (g %ₘ (X ^ Fintype.card K - X)).natDegree ≤ Fintype.card K - 2 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hrdeg : (g %ₘ (X ^ Fintype.card K - X)).natDegree < Fintype.card K := by
    simpa [natDegree_X_pow_sub_X hq] using
      natDegree_modByMonic_lt g monic_X_pow_card_sub_X X_pow_card_sub_X_ne_one
  rw [sum_eval_eq_neg_coeff_modByMonic, neg_eq_zero]
  refine ⟨fun hc ↦ ?_, fun hle ↦ coeff_eq_zero_of_natDegree_lt (by omega)⟩
  by_contra! hgt
  have heq : (g %ₘ (X ^ Fintype.card K - X)).natDegree = Fintype.card K - 1 := by omega
  have hr0 : g %ₘ (X ^ Fintype.card K - X) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at heq
    omega
  exact leadingCoeff_ne_zero.mpr hr0 (by rwa [leadingCoeff, heq])

end QuotientAndRemainder

section HermiteDickson

variable {K : Type*} [Field K] [Fintype K]

/-- Power-sum characterization of permutation polynomials over a finite field $K$ of cardinality
$q$: $f \in K[X]$ permutes $K$ if and only if $\sum_{x \in K} f(x)^t = 0$ for all
$1 \le t \le q - 2$ and $\sum_{x \in K} f(x)^{q - 1} = -1$. -/
theorem isPermutation_iff_sum_eval_pow {f : K[X]} :
    f.IsPermutation ↔
      (∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ∑ x : K, f.eval x ^ t = 0) ∧
        ∑ x : K, f.eval x ^ (Fintype.card K - 1) = -1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  refine ⟨fun hf ↦ ⟨fun t ht1 ht2 ↦ ?_, ?_⟩, fun ⟨hvan, htop⟩ ↦ ?_⟩
  · simpa only [IsPermutation.toEquiv_apply] using
      (Equiv.sum_comp hf.toEquiv (fun y : K ↦ y ^ t)).trans
        (FiniteField.sum_pow_lt_card_sub_one K t (by omega))
  · simpa only [IsPermutation.toEquiv_apply] using
      (Equiv.sum_comp hf.toEquiv (fun y : K ↦ y ^ (Fintype.card K - 1))).trans
        ((TauCeti.FiniteField.sum_pow_of_lt (by omega)).trans (ite_eq_left rfl))
  · rw [isPermutation_iff_surjective]
    intro c
    classical
    let S : Finset K := univ.filter fun x ↦ f.eval x = c
    have hind : ∀ x : K, (1 - (f.eval x - c) ^ (Fintype.card K - 1)) =
        if x ∈ S then (1 : K) else 0 := fun x ↦ by
      simp only [S, mem_filter, mem_univ, true_and]
      by_cases hxc : f.eval x = c
      · rw [ite_eq_left hxc, hxc, sub_self, zero_pow (by omega), sub_zero]
      · rw [ite_eq_right hxc, FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hxc), sub_self]
    have hcard_cast : (#S : K) = ∑ x : K, (1 - (f.eval x - c) ^ (Fintype.card K - 1)) := by
      simp_rw [hind]
      simp
    have hbinom : ∑ x : K, (f.eval x - c) ^ (Fintype.card K - 1) = -1 := by
      have hexp : ∀ x : K, (f.eval x - c) ^ (Fintype.card K - 1) =
          ∑ t ∈ range (Fintype.card K),
            ((-c) ^ (Fintype.card K - 1 - t) * ((Fintype.card K - 1).choose t : K)) *
              f.eval x ^ t := fun x ↦ by
        rw [sub_eq_add_neg, add_pow, show Fintype.card K - 1 + 1 = Fintype.card K by omega]
        refine sum_congr rfl fun t _ ↦ ?_
        ring
      simp_rw [hexp]
      rw [sum_comm]
      simp_rw [← mul_sum]
      have hmem : Fintype.card K - 1 ∈ range (Fintype.card K) := mem_range.mpr (by omega)
      rw [sum_eq_single_of_mem (Fintype.card K - 1) hmem]
      · simp [htop]
      · intro t ht htne
        rw [mem_range] at ht
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · rw [hvan t (Nat.pos_of_ne_zero ht0) (by omega), mul_zero]
    have hS1 : (#S : K) = 1 := by
      rw [hcard_cast, sum_sub_distrib, sum_const, card_univ, nsmul_one,
        Nat.cast_card_eq_zero K, hbinom, zero_sub, neg_neg]
    have hSne : S.Nonempty := by
      by_contra hsempty
      rw [not_nonempty_iff_eq_empty.mp hsempty, card_empty, Nat.cast_zero] at hS1
      exact one_ne_zero hS1.symm
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, (mem_filter.mp hx).2⟩

/-- **Hermite–Dickson criterion** over a finite field $K$ of prime characteristic $p$: a polynomial
$f \in K[X]$ permutes $K$ if and only if $f$ has a unique root in $K$ and for every integer
$1 \le t \le |K| - 2$ with $p \nmid t$, $\mathrm{natDegree}(f^t \bmod (X^{|K|} - X)) \le |K| - 2$.
-/
theorem isPermutation_iff_unique_root_and_natDegree_modByMonic_le (p : ℕ) [CharP K p] {f : K[X]} :
    f.IsPermutation ↔
      (∃! x : K, f.eval x = 0) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ¬ p ∣ t →
          (f ^ t %ₘ (X ^ Fintype.card K - X)).natDegree ≤ Fintype.card K - 2 := by
  have hp : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [isPermutation_iff_sum_eval_pow]
  refine ⟨fun ⟨hvan, htop⟩ ↦ ?_, fun ⟨⟨x₀, hx₀, huniq⟩, hmod⟩ ↦ ?_⟩
  · have hfperm : f.IsPermutation := isPermutation_iff_sum_eval_pow.mpr ⟨hvan, htop⟩
    refine ⟨⟨hfperm.toEquiv.symm 0, hfperm.eval_toEquiv_symm 0, fun x hx ↦ ?_⟩,
      fun t ht1 ht2 _ ↦ ?_⟩
    · rw [← hfperm.toEquiv_symm_eval x, hx]
    · rw [← sum_eval_eq_zero_iff_natDegree_modByMonic_le]
      simpa [eval_pow] using hvan t ht1 ht2
  · refine ⟨?_, ?_⟩
    · intro t ht1 ht2
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        by_cases hpt : p ∣ t
        · rcases hpt with ⟨m, rfl⟩
          have hm1 : 1 ≤ m := by
            rcases eq_or_ne m 0 with rfl | hm0
            · simp at ht1
            · exact Nat.pos_of_ne_zero hm0
          have hmt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.out.one_lt
          have hm_sum : ∑ x : K, f.eval x ^ m = 0 := ih m hmt hm1 (by omega)
          calc ∑ x : K, f.eval x ^ (p * m)
              = ∑ x : K, (f.eval x ^ m) ^ p := by
                  refine sum_congr rfl fun x _ ↦ ?_
                  rw [mul_comm, pow_mul]
            _ = (∑ x : K, f.eval x ^ m) ^ p := (map_sum (frobenius K p) _ univ).symm
            _ = 0 := by rw [hm_sum, zero_pow hp.out.ne_zero]
        · have hzero := (sum_eval_eq_zero_iff_natDegree_modByMonic_le (f ^ t)).mpr
            (hmod t ht1 ht2 hpt)
          simpa [eval_pow] using hzero
    · classical
      rw [← add_sum_erase univ (fun x : K ↦ f.eval x ^ (Fintype.card K - 1)) (mem_univ x₀),
        hx₀, zero_pow (by omega), zero_add]
      have herase : ∀ x ∈ univ.erase x₀, f.eval x ^ (Fintype.card K - 1) = 1 := fun x hx ↦ by
        have hne : f.eval x ≠ 0 := fun h0 ↦ (mem_erase.mp hx).1 (huniq x h0)
        exact FiniteField.pow_card_sub_one_eq_one _ hne
      rw [sum_congr rfl herase, sum_const, card_erase_of_mem (mem_univ x₀), card_univ, nsmul_one,
        Nat.cast_sub (by omega), Nat.cast_card_eq_zero K, Nat.cast_one, zero_sub]

/-- Specialization of `isPermutation_iff_unique_root_and_natDegree_modByMonic_le` to `ringChar K`.
-/
theorem isPermutation_iff_unique_root_and_natDegree_modByMonic_le_ringChar {f : K[X]} :
    f.IsPermutation ↔
      (∃! x : K, f.eval x = 0) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ¬ ringChar K ∣ t →
          (f ^ t %ₘ (X ^ Fintype.card K - X)).natDegree ≤ Fintype.card K - 2 :=
  isPermutation_iff_unique_root_and_natDegree_modByMonic_le (ringChar K)

/-- Full three-way **Hermite–Dickson equivalence** (`List.TFAE`) for $f \in K[X]$ over a finite
field $K$ of prime characteristic $p$. -/
theorem hermite_dickson_tfae (p : ℕ) [CharP K p] (f : K[X]) :
    List.TFAE
      [f.IsPermutation,
       (∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ∑ x : K, f.eval x ^ t = 0) ∧
         ∑ x : K, f.eval x ^ (Fintype.card K - 1) = -1,
       (∃! x : K, f.eval x = 0) ∧
         ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ¬ p ∣ t →
           (f ^ t %ₘ (X ^ Fintype.card K - X)).natDegree ≤ Fintype.card K - 2] := by
  tfae_have 1 ↔ 2 := isPermutation_iff_sum_eval_pow
  tfae_have 1 ↔ 3 := isPermutation_iff_unique_root_and_natDegree_modByMonic_le p
  tfae_finish

end HermiteDickson

section MonomialAndDickson

private lemma units_pow_bijective_iff_coprime {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (n : ℕ) : Function.Bijective (fun u : G ↦ u ^ n) ↔ Nat.Coprime n (Nat.card G) := by
  change Function.Bijective (powMonoidHom n : G →* G) ↔ Nat.Coprime n (Nat.card G)
  rw [← Finite.injective_iff_bijective, ← MonoidHom.ker_eq_bot_iff,
    ← Subgroup.card_eq_one, IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]

/-- At $n = 0$, the monomial $X^0 = 1$ over any nontrivial semiring $R$ is not a permutation
polynomial. -/
theorem not_isPermutation_X_pow_zero {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ (X ^ 0 : R[X]).IsPermutation := by
  simpa using not_isPermutation_C (1 : R)

/-- **Monomial permutation criterion**: over a finite field $K$ and for $n > 0$, the monomial
$X^n \in K[X]$ is a permutation polynomial of $K$ if and only if $\gcd(n, |K| - 1) = 1$. -/
theorem isPermutation_X_pow_iff {K : Type*} [Field K] [Finite K] {n : ℕ} (hn : 0 < n) :
    (X ^ n : K[X]).IsPermutation ↔ Nat.Coprime n (Nat.card K - 1) := by
  have hcard : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  rw [isPermutation_iff, ← hcard, ← units_pow_bijective_iff_coprime n,
    ← Finite.injective_iff_bijective, ← Finite.injective_iff_bijective]
  simp only [eval_pow, eval_X]
  refine ⟨fun hinj u₁ u₂ hu ↦ Units.ext (hinj (by simpa [Units.ext_iff] using hu)),
    fun hinj x₁ x₂ hx ↦ ?_⟩
  have hx' : x₁ ^ n = x₂ ^ n := hx
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    rw [zero_pow hn.ne'] at hx'
    exact (pow_eq_zero_iff hn.ne' |>.mp hx'.symm).symm
  · have hx₂ : x₂ ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hx'
      exact hx₁ (pow_eq_zero_iff hn.ne' |>.mp hx')
    have hu : Units.mk0 x₁ hx₁ ^ n = Units.mk0 x₂ hx₂ ^ n := Units.ext (by simpa using hx')
    exact congrArg Units.val (hinj hu)

private lemma exists_root_quadratic_in_extension {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (x a : K) :
    ∃ u : Extension K p 2,
      u ^ 2 - algebraMap K (Extension K p 2) x * u + algebraMap K (Extension K p 2) a = 0 := by
  let L := Extension K p 2
  let f : K[X] := X ^ 2 - C x * X + C a
  have hrew : f = X ^ 2 - (C x * X - C a) := by
    change X ^ 2 - C x * X + C a = X ^ 2 - (C x * X - C a)
    ring
  have hdeg : (C x * X - C a : K[X]).degree < (X ^ 2 : K[X]).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le x).trans_lt (by simp)
    · exact degree_C_le.trans_lt (by simp)
  have hf_monic : f.Monic := hrew ▸ (monic_X_pow 2).sub_of_left hdeg
  have hf_deg : f.natDegree = 2 := by
    have hd : f.degree = 2 := by
      rw [hrew, degree_sub_eq_left_of_degree_lt hdeg, degree_X_pow]
      rfl
    exact natDegree_eq_of_degree_eq_some hd
  by_cases hirr : Irreducible f
  · have hdvd : f ∣ X ^ Nat.card K ^ 2 - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hf_deg])
    have hsplits : (f.map (algebraMap K L)).Splits :=
      (IsSplittingField.splits L (X ^ Nat.card K ^ 2 - X)).of_dvd
        (Polynomial.map_ne_zero
          (X_pow_sub_X_ne_zero (Nat.one_lt_pow two_ne_zero Finite.one_lt_card)))
        (Polynomial.map_dvd (algebraMap K L) hdvd)
    obtain ⟨u, hu⟩ := hsplits.exists_eval_eq_zero (by
      rw [degree_map_eq_of_injective (algebraMap K L).injective,
        degree_eq_natDegree hf_monic.ne_zero, hf_deg]
      decide)
    refine ⟨u, ?_⟩
    simpa [f] using hu
  · obtain ⟨g, hgi, hgdvd⟩ := exists_irreducible_of_natDegree_pos
      (by rw [hf_deg]; positivity : 0 < f.natDegree)
    have hg_le : g.natDegree ≤ 2 := hf_deg ▸ natDegree_le_of_dvd hgdvd hf_monic.ne_zero
    have hg_pos : 0 < g.natDegree := hgi.natDegree_pos
    have hg_ne2 : g.natDegree ≠ 2 := by
      intro hg2
      exact hirr ((associated_of_dvd_of_natDegree_le hgdvd hf_monic.ne_zero
        (by omega)).irreducible hgi)
    have hg1 : g.natDegree = 1 := by omega
    obtain ⟨t, ht⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hg1)
    have hft : f.eval t = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hgdvd ht
    refine ⟨algebraMap K L t, ?_⟩
    have := congrArg (algebraMap K L) hft
    simpa [f] using this

private lemma exists_mem_sq_ne {F : Type*} [Field F]
    {S : Finset F} {r : ℕ} (hr_prime : r.Prime) (hr_ne2 : r ≠ 2)
    (hr_dvd : r ∣ #S) (hS_even : ringChar F ≠ 2 → 2 ∣ #S) (hS_pos : 0 < #S) (c : F) :
    ∃ u ∈ S, u ^ 2 ≠ c := by
  classical
  let bad : Finset F := S.filter fun u : F ↦ u ^ 2 = c
  have hlt : #bad < #S := by
    have hr_ge3 : 3 ≤ r := by
      have := hr_prime.two_le
      omega
    by_cases hchar2 : ringChar F = 2
    · have : CharP F 2 := ringChar.of_eq hchar2
      have hbad1 : #bad ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦
        frobenius_inj F 2 (((mem_filter.mp hu₁).2).trans ((mem_filter.mp hu₂).2).symm)
      have h3 : 3 ≤ #S := hr_ge3.trans (Nat.le_of_dvd hS_pos hr_dvd)
      omega
    · have h2_dvd : 2 ∣ #S := hS_even hchar2
      have hcop2r : Nat.Coprime 2 r :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2r ↦
          hr_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr_prime).mp h2r).symm
      have h6 : 6 ≤ #S := by
        have hdvd2r : 2 * r ∣ #S := hcop2r.mul_dvd_of_dvd_of_dvd h2_dvd hr_dvd
        have := Nat.le_of_dvd hS_pos hdvd2r
        omega
      have hbad2 : #bad ≤ 2 :=
        (card_le_degree_of_subset_roots (p := X ^ 2 - C c) fun u hu ↦ by
          rw [mem_roots (X_pow_sub_C_ne_zero two_pos c)]
          simpa [sub_eq_zero] using (mem_filter.mp hu).2).trans (by rw [natDegree_X_pow_sub_C])
      omega
  have hnot_sub : ¬ S ⊆ bad := fun hsub ↦
    hlt.not_ge (card_le_card hsub)
  obtain ⟨u, huS, hubad⟩ := Finset.not_subset.mp hnot_sub
  exact ⟨u, huS, fun hsq ↦ hubad (mem_filter.mpr ⟨huS, hsq⟩)⟩

private lemma inversive_eq_iff {E : Type*} [Field E] (b : E) {v₁ v₂ : E}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    v₁ + b * v₁⁻¹ = v₂ + b * v₂⁻¹ ↔ v₁ = v₂ ∨ v₁ * v₂ = b := by
  have hdiff : (v₁ + b * v₁⁻¹ - (v₂ + b * v₂⁻¹)) * (v₁ * v₂) =
      (v₁ - v₂) * (v₁ * v₂ - b) := by
    field_simp [hv₁, hv₂]
    ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hv₁ hv₂), hdiff, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

private lemma dickson_one_injective_of_coprime {K : Type*} [Field K] [Finite K] (n : ℕ)
    {a : K} (ha : a ≠ 0) (hcop : Nat.Coprime n (Nat.card K ^ 2 - 1)) :
    Function.Injective fun x : K ↦ (dickson 1 a n).eval x := by
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let L := Extension K p 2
  have hcardLu : Nat.card Lˣ = Nat.card K ^ 2 - 1 := by
    rw [Nat.card_units, natCard_extension K p 2]
  have haL : algebraMap K L a ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha
  have hinj_Lu : Function.Injective (fun u : Lˣ ↦ u ^ n) :=
    ((units_pow_bijective_iff_coprime n).mpr (hcardLu.symm ▸ hcop)).1
  have hdickson_map (x : K) :
      algebraMap K L ((dickson 1 a n).eval x) =
        (dickson 1 (algebraMap K L a) n).eval (algebraMap K L x) := by
    rw [← map_dickson (algebraMap K L), eval_map_algebraMap, aeval_algebraMap_apply,
      coe_aeval_eq_eval]
  intro x₁ x₂ hxeq
  obtain ⟨u₁, hu₁_quad⟩ := exists_root_quadratic_in_extension p x₁ a
  obtain ⟨u₂, hu₂_quad⟩ := exists_root_quadratic_in_extension p x₂ a
  have hu₁0 : u₁ ≠ 0 := by rintro rfl; exact haL (by simpa using hu₁_quad)
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; exact haL (by simpa using hu₂_quad)
  have hpsi₁ : u₁ + algebraMap K L a * u₁⁻¹ = algebraMap K L x₁ := by
    apply mul_right_cancel₀ hu₁0
    rw [add_mul, inv_mul_cancel_right₀ hu₁0, ← sq]
    linear_combination hu₁_quad
  have hpsi₂ : u₂ + algebraMap K L a * u₂⁻¹ = algebraMap K L x₂ := by
    apply mul_right_cancel₀ hu₂0
    rw [add_mul, inv_mul_cancel_right₀ hu₂0, ← sq]
    linear_combination hu₂_quad
  have hxeq' : (dickson 1 a n).eval x₁ = (dickson 1 a n).eval x₂ := hxeq
  have hdL : (dickson 1 (algebraMap K L a) n).eval (u₁ + algebraMap K L a * u₁⁻¹) =
      (dickson 1 (algebraMap K L a) n).eval (u₂ + algebraMap K L a * u₂⁻¹) := by
    rw [hpsi₁, hpsi₂, ← hdickson_map, ← hdickson_map, hxeq']
  rw [dickson_one_eval_add (by field_simp [hu₁0]) n,
    dickson_one_eval_add (by field_simp [hu₂0]) n] at hdL
  have hdL' : u₁ ^ n + (algebraMap K L a) ^ n * (u₁ ^ n)⁻¹ =
      u₂ ^ n + (algebraMap K L a) ^ n * (u₂ ^ n)⁻¹ := by
    simpa only [mul_pow, inv_pow] using hdL
  rcases (inversive_eq_iff ((algebraMap K L a) ^ n) (pow_ne_zero n hu₁0)
    (pow_ne_zero n hu₂0)).mp hdL' with hu_pow | hprod_pow
  · have hu_unit : Units.mk0 u₁ hu₁0 ^ n = Units.mk0 u₂ hu₂0 ^ n :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hu_pow)
    have hu_eq : u₁ = u₂ := congrArg Units.val (hinj_Lu hu_unit)
    apply (algebraMap K L).injective
    rw [← hpsi₁, ← hpsi₂, hu_eq]
  · have hunit_eq : (Units.mk0 u₁ hu₁0 * Units.mk0 u₂ hu₂0) ^ n =
        Units.mk0 (algebraMap K L a) haL ^ n :=
      Units.ext (by
        simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, mul_pow, hprod_pow])
    have hprod_eq : u₁ * u₂ = algebraMap K L a := by
      simpa using congrArg Units.val (hinj_Lu hunit_eq)
    apply (algebraMap K L).injective
    rw [← hpsi₁, ← hpsi₂, (inversive_eq_iff (algebraMap K L a) hu₁0 hu₂0).mpr (Or.inr hprod_eq)]

private lemma not_dickson_one_injective_of_odd_prime_dvd_sub {K : Type*} [Field K] [Finite K]
    {n r : ℕ} (hr_prime : r.Prime) (hr2 : r ≠ 2) (hr_dvd_n : r ∣ n)
    (hr_qm1 : r ∣ Nat.card K - 1) (a : K) :
    ¬ Function.Injective fun x : K ↦ (dickson 1 a n).eval x := by
  intro hinj
  have : Fact r.Prime := ⟨hr_prime⟩
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite Kˣ
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hr_card : r ∣ Fintype.card Kˣ := by rwa [← Nat.card_eq_fintype_card, Nat.card_units]
  obtain ⟨ζ, hζ_ord⟩ := exists_prime_orderOf_dvd_card r hr_card
  have hζ_ne1 : (ζ : K) ≠ 1 := fun h1 ↦
    hr_prime.ne_one ((hζ_ord.symm.trans (congrArg orderOf (Units.ext h1))).trans orderOf_one)
  have hζ_pow_n : (ζ : K) ^ n = 1 := by
    rcases hr_dvd_n with ⟨m, rfl⟩
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← hζ_ord, pow_orderOf_eq_one, Units.val_one, one_pow]
  classical
  let unitsSet : Finset K := univ.erase 0
  have hcard_u : #unitsSet = Nat.card K - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, ← Nat.card_eq_fintype_card]
  obtain ⟨u, hu_mem, hu_sq⟩ := exists_mem_sq_ne (S := unitsSet) hr_prime hr2 (hcard_u ▸ hr_qm1)
    (fun hchar2 ↦ by
      have hodd_q := FiniteField.odd_card_of_char_ne_two hchar2
      rw [hcard_u, Nat.card_eq_fintype_card]
      omega)
    (by omega) (a * (↑ζ⁻¹ : K))
  have hu0 : u ≠ 0 := (mem_erase.mp hu_mem).1
  let u₂ : K := (ζ : K) * u
  have hu₂0 : u₂ ≠ 0 := mul_ne_zero ζ.ne_zero hu0
  have hx12_ne : u + a * u⁻¹ ≠ u₂ + a * u₂⁻¹ := by
    intro hpsi_eq
    rcases (inversive_eq_iff a hu0 hu₂0).mp hpsi_eq with huv | hprod
    · exact hζ_ne1 (mul_right_cancel₀ hu0 (by simpa [u₂, one_mul] using huv)).symm
    · apply hu_sq
      have hprod' : (ζ : K) * u ^ 2 = a := by
        calc (ζ : K) * u ^ 2 = u * u₂ := by simp [u₂]; ring
          _ = a := hprod
      rw [← hprod', mul_comm (ζ : K), mul_assoc, Units.mul_inv, mul_one]
  have hd_eq : (dickson 1 a n).eval (u + a * u⁻¹) = (dickson 1 a n).eval (u₂ + a * u₂⁻¹) := by
    rw [dickson_one_eval_add (by field_simp [hu0] : u * (a * u⁻¹) = a) n,
      dickson_one_eval_add (by field_simp [hu₂0] : u₂ * (a * u₂⁻¹) = a) n]
    have hpow1 : u₂ ^ n = u ^ n := by simp [u₂, mul_pow, hζ_pow_n]
    rw [hpow1, mul_pow, mul_pow, inv_pow, inv_pow, hpow1]
  exact hx12_ne (hinj hd_eq)

private lemma not_dickson_one_injective_of_odd_prime_dvd_add {K : Type*} [Field K] [Finite K]
    {n r : ℕ} (hr_prime : r.Prime) (hr2 : r ≠ 2) (hr_dvd_n : r ∣ n)
    (hr_qp1 : r ∣ Nat.card K + 1) {a : K} (ha : a ≠ 0) :
    ¬ Function.Injective fun x : K ↦ (dickson 1 a n).eval x := by
  intro hinj
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : Fact r.Prime := ⟨hr_prime⟩
  let L := Extension K p 2
  let q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have hsq : (q - 1 + 1) ^ 2 = (q - 1) * (q + 1) + 1 := by
      rw [show q + 1 = (q - 1) + 2 by omega]; ring
    rw [show q - 1 + 1 = q by omega] at hsq
    omega
  have hcardL : Nat.card L = q ^ 2 := natCard_extension K p 2
  have hcardLu : Nat.card Lˣ = q ^ 2 - 1 := by rw [Nat.card_units, hcardL]
  have haL : algebraMap K L a ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha
  have haL_fix : (algebraMap K L a) ^ q = algebraMap K L a := by
    let _ := Fintype.ofFinite K
    rw [← map_pow, show q = Fintype.card K from Nat.card_eq_fintype_card, FiniteField.pow_card]
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite Lˣ
  have hr_cardL : r ∣ Fintype.card Lˣ := by
    rw [← Nat.card_eq_fintype_card, hcardLu, hfac]
    exact dvd_mul_of_dvd_right hr_qp1 (q - 1)
  obtain ⟨ζ, hζ_ord⟩ := exists_prime_orderOf_dvd_card r hr_cardL
  have hζ_ne1 : (ζ : L) ≠ 1 := fun h1 ↦
    hr_prime.ne_one ((hζ_ord.symm.trans (congrArg orderOf (Units.ext h1))).trans orderOf_one)
  have hζ_qp1 : (ζ : L) ^ (q + 1) = 1 := by
    rcases hr_qp1 with ⟨m, hm⟩
    rw [hm, pow_mul, ← Units.val_pow_eq_pow_val, ← hζ_ord, pow_orderOf_eq_one, Units.val_one,
      one_pow]
  have hζ_pow_n : (ζ : L) ^ n = 1 := by
    rcases hr_dvd_n with ⟨m, rfl⟩
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← hζ_ord, pow_orderOf_eq_one, Units.val_one, one_pow]
  obtain ⟨u₀, hu₀_norm⟩ := FiniteField.unitsMap_norm_surjective K L (Units.mk0 a ha)
  have hu₀_qp1 : (u₀ : L) ^ (q + 1) = algebraMap K L a := by
    have hnorm_exp : (Nat.card L - 1) / (Nat.card K - 1) = q + 1 := by
      rw [hcardL, hfac, Nat.mul_div_cancel_left _ (by omega)]
    rw [← hnorm_exp, ← FiniteField.algebraMap_norm_eq_pow]
    simpa using congrArg (fun v : Kˣ ↦ algebraMap K L (v : K)) hu₀_norm
  let G₁ : Subgroup Lˣ := (powMonoidHom (q + 1) : Lˣ →* Lˣ).ker
  have hcardG₁ : Nat.card G₁ = q + 1 := by
    rw [IsCyclic.card_powMonoidHom_ker, hcardLu, hfac, mul_comm (q - 1)]
    exact Nat.gcd_mul_right_left (q - 1) (q + 1)
  classical
  let emb : G₁ ↪ L := ⟨fun g ↦ (u₀ : L) * (g.val : L), fun g₁ g₂ hg ↦
    Subtype.ext (Units.ext (mul_left_cancel₀ u₀.ne_zero hg))⟩
  let Tset : Finset L := univ.map emb
  have hcardT : #Tset = q + 1 := by
    rw [card_map, card_univ, ← Nat.card_eq_fintype_card, hcardG₁]
  obtain ⟨u, hu_T, hu_sq⟩ := exists_mem_sq_ne (S := Tset) hr_prime hr2 (hcardT ▸ hr_qp1)
    (fun hchar2 ↦ by
      have hodd_L := FiniteField.odd_card_of_char_ne_two hchar2
      have hq2_odd : (q ^ 2) % 2 = 1 := by rwa [← hcardL, Nat.card_eq_fintype_card]
      have hodd_q : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · exfalso
          have : 2 ∣ q ^ 2 := dvd_pow (Nat.dvd_of_mod_eq_zero h0) two_ne_zero
          omega
        · exact h1
      rw [hcardT]
      omega)
    (by omega) (algebraMap K L a * (↑ζ⁻¹ : L))
  have hu_qp1 : u ^ (q + 1) = algebraMap K L a := by
    obtain ⟨g, _, rfl⟩ := mem_map.mp hu_T
    have hg1 : (g.val : L) ^ (q + 1) = 1 := by
      have hg_ker : g.val ^ (q + 1) = 1 := g.property
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hg_ker
    change ((u₀ : L) * (g.val : L)) ^ (q + 1) = algebraMap K L a
    rw [mul_pow, hu₀_qp1, hg1, mul_one]
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hu_qp1; exact haL hu_qp1.symm
  let u₂ : L := (ζ : L) * u
  have hu₂0 : u₂ ≠ 0 := mul_ne_zero ζ.ne_zero hu0
  have hu₂_qp1 : u₂ ^ (q + 1) = algebraMap K L a := by simp [u₂, mul_pow, hζ_qp1, hu_qp1]
  have hmemK {v : L} (hv0 : v ≠ 0) (hv_qp1 : v ^ (q + 1) = algebraMap K L a) :
      v + algebraMap K L a * v⁻¹ ∈ Set.range (algebraMap K L) := by
    rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
    have hadd_q : (v + algebraMap K L a * v⁻¹) ^ q =
        v ^ q + (algebraMap K L a) ^ q * (v ^ q)⁻¹ := by
      let _ := Fintype.ofFinite K
      have h := map_add (_root_.FiniteField.frobeniusAlgHom K L) v (algebraMap K L a * v⁻¹)
      change (v + algebraMap K L a * v⁻¹) ^ Fintype.card K =
        v ^ Fintype.card K + (algebraMap K L a * v⁻¹) ^ Fintype.card K at h
      rwa [← Nat.card_eq_fintype_card, mul_pow, inv_pow] at h
    have hvq : v ^ q = algebraMap K L a * v⁻¹ :=
      mul_right_cancel₀ hv0 (by rw [← pow_succ, hv_qp1, inv_mul_cancel_right₀ hv0])
    rw [hadd_q, haL_fix, hvq]
    field_simp [hv0, haL]
    ring
  obtain ⟨x₁, hx₁⟩ := hmemK hu0 hu_qp1
  obtain ⟨x₂, hx₂⟩ := hmemK hu₂0 hu₂_qp1
  have hx12_ne : x₁ ≠ x₂ := by
    intro hx12
    have hpsi_eq : u + algebraMap K L a * u⁻¹ = u₂ + algebraMap K L a * u₂⁻¹ :=
      hx₁.symm.trans ((congrArg (algebraMap K L) hx12).trans hx₂)
    rcases (inversive_eq_iff (algebraMap K L a) hu0 hu₂0).mp hpsi_eq with huv | hprod
    · exact hζ_ne1 (mul_right_cancel₀ hu0 (by simpa [u₂, one_mul] using huv)).symm
    · apply hu_sq
      have hprod' : (ζ : L) * u ^ 2 = algebraMap K L a := by
        calc (ζ : L) * u ^ 2 = u * u₂ := by simp [u₂]; ring
          _ = algebraMap K L a := hprod
      rw [← hprod', mul_comm (ζ : L), mul_assoc, Units.mul_inv, mul_one]
  have hd_eq : (dickson 1 a n).eval x₁ = (dickson 1 a n).eval x₂ := by
    apply (algebraMap K L).injective
    have hdickson_map (x : K) :
        algebraMap K L ((dickson 1 a n).eval x) =
          (dickson 1 (algebraMap K L a) n).eval (algebraMap K L x) := by
      rw [← map_dickson (algebraMap K L), eval_map_algebraMap, aeval_algebraMap_apply,
        coe_aeval_eq_eval]
    rw [hdickson_map, hdickson_map, hx₁, hx₂,
      dickson_one_eval_add (by field_simp [hu0]) n,
      dickson_one_eval_add (by field_simp [hu₂0]) n]
    have hpow1 : u₂ ^ n = u ^ n := by simp [u₂, mul_pow, hζ_pow_n]
    rw [hpow1, mul_pow, mul_pow, inv_pow, inv_pow, hpow1]
  exact hx12_ne (hinj hd_eq)

/-- **Dickson's permutation theorem**: over a finite field $K$, for every integer $n \ge 0$ and
nonzero parameter $a \neq 0$ in $K$, the $n$-th Dickson polynomial of the first kind
$D_n(X, a) \in K[X]$ is a permutation polynomial of $K$ if and only if $\gcd(n, |K|^2 - 1) = 1$. -/
theorem isPermutation_dickson_one_iff {K : Type*} [Field K] [Finite K] {n : ℕ} {a : K}
    (ha : a ≠ 0) :
    (dickson 1 a n).IsPermutation ↔ Nat.Coprime n (Nat.card K ^ 2 - 1) := by
  rw [isPermutation_iff_injective]
  refine ⟨fun hinj ↦ ?_, dickson_one_injective_of_coprime n ha⟩
  by_contra hnotcop
  obtain ⟨r, hr_prime, hr_dvd_n, hr_dvd_q2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
  by_cases hr2 : r = 2
  · subst hr2
    have hne1 : (-1 : K) ≠ 1 := by
      have hq : 2 ≤ Nat.card K := Finite.one_lt_card
      have hodd_q : Odd (Nat.card K) := by
        rcases Nat.even_or_odd (Nat.card K) with ⟨k, hk⟩ | hodd
        · exfalso
          rcases hr_dvd_q2 with ⟨m, hm⟩
          have hq2 : Nat.card K ^ 2 = 4 * (k * k) := by rw [hk]; ring
          rw [hq2] at hm
          have : 1 ≤ k * k := by
            have : 1 ≤ k := by omega
            nlinarith
          omega
        · exact hodd
      exact Ring.neg_one_ne_one_of_char_ne_two
        (TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd_q)
    exact hne1 (hinj ((dickson_eval_neg 1 a 1 n).trans
      (by rw [(even_iff_two_dvd.mpr hr_dvd_n).neg_one_pow, one_mul])))
  · have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have hfac : Nat.card K ^ 2 - 1 = (Nat.card K - 1) * (Nat.card K + 1) := by
      have hsq : (Nat.card K - 1 + 1) ^ 2 = (Nat.card K - 1) * (Nat.card K + 1) + 1 := by
        rw [show Nat.card K + 1 = (Nat.card K - 1) + 2 by omega]; ring
      rw [show Nat.card K - 1 + 1 = Nat.card K by omega] at hsq
      omega
    rw [hfac] at hr_dvd_q2
    rcases hr_prime.dvd_mul.mp hr_dvd_q2 with hr_qm1 | hr_qp1
    · exact not_dickson_one_injective_of_odd_prime_dvd_sub hr_prime hr2 hr_dvd_n hr_qm1 a hinj
    · exact not_dickson_one_injective_of_odd_prime_dvd_add hr_prime hr2 hr_dvd_n hr_qp1 ha hinj

end MonomialAndDickson

end FiniteField
