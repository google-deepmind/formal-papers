module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.DualNumber.Polynomial

/-!
# First-Order Taylor Calculus and Truncated Polynomial Quotients on Dual Numbers

This module develops polynomial and multivariate polynomial evaluation over the dual numbers `A[ε]`
(`DualNumber A`) together with canonical quotient-algebra presentations of `R[ε]`, building on
`Mathlib.Algebra.DualNumber`, `Mathlib.Algebra.Polynomial.Taylor`, `Mathlib.RingTheory.AdjoinRoot`,
and `TauCeti.Algebra.DualNumber.Polynomial`:

1. **Univariate first-order Taylor expansion (`DualNumber.aeval_inl_add_inr`)**: over any
   commutative `R`-algebra `A` (`[CommSemiring R] [CommSemiring A] [Algebra R A]`), evaluating a
   univariate polynomial `p : R[X]` at `inl a + inr b = a + b ε` yields
   `inl (aeval a p) + inr (aeval a p.derivative * b)`, without requiring subtraction on `R` or `A`.
   Together with `TauCeti`'s `DualNumber.aeval_eps`, this identifies the vanishing locus and ideal
   kernel of `aeval (ε : R[ε])` with `Ideal.span {X ^ 2}`.
2. **Truncated polynomial presentations (`DualNumber.adjoinRootXSqAlgEquiv`,
   `DualNumber.quotientSpanXSqAlgEquiv`, `DualNumber.adjoinRootSubCSqAlgEquiv`)**: explicit
   `R`-algebra isomorphisms `AdjoinRoot (X ^ 2 : R[X]) ≃ₐ[R] R[ε]`,
   `(R[X] ⧸ Ideal.span {X ^ 2}) ≃ₐ[R] R[ε]`, and the shifted jet presentation
   `AdjoinRoot ((X - C c) ^ 2 : R[X]) ≃ₐ[R] R[ε]` sending `root ((X - C c) ^ 2)` to `inl c + ε` and
   `mk ((X - C c) ^ 2) p` to `inl (p.eval c) + inr (p.derivative.eval c)`.
3. **Multivariate directional Taylor expansion (`MvPolynomial.aeval_inl_add_inr_finsupp`,
   `MvPolynomial.aeval_inl_add_inr_vars`)**: over any commutative `R`-algebra `A`
   (`[CommSemiring R] [CommSemiring A] [Algebra R A]`), evaluating `p : MvPolynomial σ R` at a
   perturbed tuple `i ↦ inl (a i) + inr (b i)` expands in scalar and directional partial-derivative
   parts, both along a finitely supported perturbation `b : σ →₀ A` and along an arbitrary
   perturbation `b : σ → A` summed over `p.vars`.

## Main declarations

- `DualNumber.aeval_inl_add_inr`, `DualNumber.fst_aeval_inl_add_inr`,
  `DualNumber.snd_aeval_inl_add_inr`, `DualNumber.aeval_inl_add_smul_eps`: univariate first-order
  Taylor formula on `A[ε]` over commutative semirings.
- `DualNumber.aeval_eps_eq_zero_iff`, `DualNumber.ker_aeval_eps`: kernel of `aeval (ε : R[ε])` as
  `Ideal.span {X ^ 2}`.
- `DualNumber.adjoinRootXSqAlgEquiv`, `DualNumber.quotientSpanXSqAlgEquiv`,
  `DualNumber.adjoinRootSubCSqAlgEquiv`: explicit `R`-algebra equivalences with truncated and
  shifted polynomial quotients.
- `MvPolynomial.aeval_inl_add_inr_finsupp`, `MvPolynomial.aeval_inl_add_inr_vars`: multivariate
  first-order directional Taylor expansion over `A[ε]`.
- `DualNumber.adjoinRootSubCSqAlgEquiv_int_witness`,
  `MvPolynomial.aeval_inl_add_inr_vars_nat_int_witness`: concrete non-vacuity witnesses over `ℤ`.

## References

* Joel A. Shelton, *Near-Trinions: Complete Classification of Unital Three-Dimensional Real
  Associative Algebras*, arXiv:2606.12773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial TrivSqZeroExt DualNumber

namespace DualNumber

/-! ### 1. Univariate first-order Taylor expansion and kernel at `ε` -/

section Taylor

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- First-order Taylor expansion over `A[ε]` for any commutative `R`-algebra `A`: evaluating
`p : R[X]` at `inl a + inr b` produces scalar part `aeval a p` and infinitesimal part
`aeval a p.derivative * b`. -/
theorem aeval_inl_add_inr (p : R[X]) (a b : A) :
    aeval (inl a + inr b : A[ε]) p =
      inl (aeval a p) + inr (aeval a p.derivative * b) := by
  induction p using Polynomial.induction_on with
  | C r =>
    simp [algebraMap_eq_inl']
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, derivative_add, map_add, map_add, add_mul, inl_add, inr_add]
    abel
  | monomial n r ih =>
    have hmul : C r * X ^ (n + 1) = C r * X ^ n * X := by rw [pow_succ, mul_assoc]
    rw [hmul, map_mul, ih, aeval_X]
    ext
    · simp
    · rw [← hmul, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
      cases n with
      | zero =>
        simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, aeval_C, map_pow,
          aeval_X, map_add, map_natCast, map_one, DualNumber.snd_mul, fst_add, fst_inl, fst_inr,
          add_zero, snd_add, snd_inl, snd_inr, zero_add]
        ring

/-- Variant of `DualNumber.aeval_inl_add_inr` written in terms of `b • ε`. -/
theorem aeval_inl_add_smul_eps (p : R[X]) (a b : A) :
    aeval (inl a + b • (ε : A[ε])) p =
      inl (aeval a p) + (aeval a p.derivative * b) • (ε : A[ε]) := by
  simpa only [inr_eq_smul_eps] using aeval_inl_add_inr p a b

/-- The scalar coordinate of `aeval (inl a + inr b) p` is `aeval a p`. -/
theorem fst_aeval_inl_add_inr (p : R[X]) (a b : A) :
    (aeval (inl a + inr b : A[ε]) p).fst = aeval a p := by
  rw [aeval_inl_add_inr]
  simp

/-- The infinitesimal coordinate of `aeval (inl a + inr b) p` is `aeval a p.derivative * b`. -/
theorem snd_aeval_inl_add_inr (p : R[X]) (a b : A) :
    (aeval (inl a + inr b : A[ε]) p).snd = aeval a p.derivative * b := by
  rw [aeval_inl_add_inr]
  simp

/-- The scalar coordinate of `aeval (inl a + b • ε) p` is `aeval a p`. -/
@[simp, grind =]
theorem fst_aeval_inl_add_smul_eps (p : R[X]) (a b : A) :
    (aeval (inl a + b • (ε : A[ε])) p).fst = aeval a p := by
  rw [aeval_inl_add_smul_eps]
  simp

/-- The infinitesimal coordinate of `aeval (inl a + b • ε) p` is `aeval a p.derivative * b`. -/
@[simp, grind =]
theorem snd_aeval_inl_add_smul_eps (p : R[X]) (a b : A) :
    (aeval (inl a + b • (ε : A[ε])) p).snd = aeval a p.derivative * b := by
  rw [aeval_inl_add_smul_eps]
  simp

/-- Over any commutative semiring `R`, a polynomial `p : R[X]` vanishes at `ε : R[ε]` if and only
if both its constant and linear coefficients vanish (`X ^ 2 ∣ p`). -/
theorem aeval_eps_eq_zero_iff {p : R[X]} :
    aeval (ε : R[ε]) p = 0 ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
  have heps : (ε : R[ε]) = inl 0 + inr 1 := by ext <;> simp
  rw [heps, TrivSqZeroExt.ext_iff, fst_aeval_inl_add_inr, snd_aeval_inl_add_inr]
  simp [← coeff_zero_eq_aeval_zero', coeff_derivative]

variable (R) in
/-- Over any commutative semiring `R`, the kernel of `Polynomial.aeval (ε : R[ε])` is the principal
ideal generated by `X ^ 2`. -/
theorem ker_aeval_eps :
    RingHom.ker (aeval (ε : R[ε])).toRingHom = Ideal.span ({X ^ 2} : Set R[X]) := by
  ext p
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eps_eq_zero_iff,
    Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · rintro ⟨h0, h1⟩ d hd
    interval_cases d
    · exact h0
    · exact h1
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega)⟩

end Taylor

/-! ### 2. Quotient-algebra presentations `R[X]/(X²)` and `R[X]/((X - c)²)` -/

section Quotients

variable (R : Type*) [CommRing R]

/-- Canonical `R`-algebra isomorphism `AdjoinRoot (X ^ 2 : R[X]) ≃ₐ[R] R[ε]` sending
`AdjoinRoot.root (X ^ 2)` to `ε` and `ε` to `AdjoinRoot.root (X ^ 2)`. -/
noncomputable def adjoinRootXSqAlgEquiv : AdjoinRoot (X ^ 2 : R[X]) ≃ₐ[R] R[ε] :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (X ^ 2 : R[X]) (Algebra.ofId R R[ε]) ε
      (by simp [sq]))
    (DualNumber.lift ⟨(Algebra.ofId R (AdjoinRoot (X ^ 2 : R[X])),
        AdjoinRoot.root (X ^ 2 : R[X])),
      by
        change AdjoinRoot.root (X ^ 2 : R[X]) * AdjoinRoot.root (X ^ 2 : R[X]) = 0
        rw [← sq, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self],
      fun _ ↦ Commute.all _ _⟩)
    (DualNumber.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- Explicit forward `AlgHom` formula for `DualNumber.adjoinRootXSqAlgEquiv`. -/
theorem adjoinRootXSqAlgEquiv_def (x : AdjoinRoot (X ^ 2 : R[X])) :
    adjoinRootXSqAlgEquiv R x =
      AdjoinRoot.liftAlgHom (X ^ 2 : R[X]) (Algebra.ofId R R[ε]) ε (by simp [sq]) x :=
  rfl

variable {R}

/-- `adjoinRootXSqAlgEquiv R` sends `AdjoinRoot.root (X ^ 2)` to `ε`. -/
@[simp, grind =]
theorem adjoinRootXSqAlgEquiv_root :
    adjoinRootXSqAlgEquiv R (AdjoinRoot.root (X ^ 2 : R[X])) = ε := by
  simp [adjoinRootXSqAlgEquiv]

/-- `adjoinRootXSqAlgEquiv R` sends `AdjoinRoot.mk (X ^ 2) p` to `aeval ε p`. -/
@[simp, grind =]
theorem adjoinRootXSqAlgEquiv_mk (p : R[X]) :
    adjoinRootXSqAlgEquiv R (AdjoinRoot.mk (X ^ 2 : R[X]) p) = aeval (ε : R[ε]) p := by
  simp [adjoinRootXSqAlgEquiv, aeval_def]

/-- Scalar coordinate of `adjoinRootXSqAlgEquiv R (AdjoinRoot.mk (X ^ 2) p)`. -/
theorem fst_adjoinRootXSqAlgEquiv_mk (p : R[X]) :
    (adjoinRootXSqAlgEquiv R (AdjoinRoot.mk (X ^ 2 : R[X]) p)).fst = p.coeff 0 := by
  simp

/-- Infinitesimal coordinate of `adjoinRootXSqAlgEquiv R (AdjoinRoot.mk (X ^ 2) p)`. -/
theorem snd_adjoinRootXSqAlgEquiv_mk (p : R[X]) :
    (adjoinRootXSqAlgEquiv R (AdjoinRoot.mk (X ^ 2 : R[X]) p)).snd = p.coeff 1 := by
  simp

/-- `(adjoinRootXSqAlgEquiv R).symm` sends `ε` to `AdjoinRoot.root (X ^ 2)`. -/
@[simp, grind =]
theorem adjoinRootXSqAlgEquiv_symm_eps :
    (adjoinRootXSqAlgEquiv R).symm ε = AdjoinRoot.root (X ^ 2 : R[X]) := by
  simp [adjoinRootXSqAlgEquiv]

/-- `(adjoinRootXSqAlgEquiv R).symm` sends `inl a` to `AdjoinRoot.of (X ^ 2) a`. -/
@[simp, grind =]
theorem adjoinRootXSqAlgEquiv_symm_inl (a : R) :
    (adjoinRootXSqAlgEquiv R).symm (inl a) = AdjoinRoot.of (X ^ 2 : R[X]) a := by
  simp [adjoinRootXSqAlgEquiv]

variable (R) in
/-- Canonical `R`-algebra isomorphism `(R[X] ⧸ Ideal.span {X ^ 2}) ≃ₐ[R] R[ε]` induced by
evaluating polynomials at `ε`. -/
noncomputable def quotientSpanXSqAlgEquiv :
    (R[X] ⧸ Ideal.span ({X ^ 2} : Set R[X])) ≃ₐ[R] R[ε] :=
  adjoinRootXSqAlgEquiv R

/-- Explicit definition of `DualNumber.quotientSpanXSqAlgEquiv` via `adjoinRootXSqAlgEquiv`. -/
theorem quotientSpanXSqAlgEquiv_def :
    quotientSpanXSqAlgEquiv R = adjoinRootXSqAlgEquiv R :=
  rfl

/-- `quotientSpanXSqAlgEquiv R` sends the coset of `p : R[X]` to `aeval ε p`. -/
@[simp, grind =]
theorem quotientSpanXSqAlgEquiv_mk (p : R[X]) :
    quotientSpanXSqAlgEquiv R (Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set R[X])) p) =
      aeval (ε : R[ε]) p :=
  adjoinRootXSqAlgEquiv_mk p

/-- Scalar coordinate of `quotientSpanXSqAlgEquiv R` applied to the class of `p`. -/
theorem fst_quotientSpanXSqAlgEquiv_mk (p : R[X]) :
    (quotientSpanXSqAlgEquiv R
      (Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set R[X])) p)).fst = p.coeff 0 := by
  simp

/-- Infinitesimal coordinate of `quotientSpanXSqAlgEquiv R` applied to the class of `p`. -/
theorem snd_quotientSpanXSqAlgEquiv_mk (p : R[X]) :
    (quotientSpanXSqAlgEquiv R
      (Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set R[X])) p)).snd = p.coeff 1 := by
  simp

/-- `(quotientSpanXSqAlgEquiv R).symm` sends `ε` to the coset of `X`. -/
@[simp, grind =]
theorem quotientSpanXSqAlgEquiv_symm_eps :
    (quotientSpanXSqAlgEquiv R).symm ε =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set R[X])) X :=
  adjoinRootXSqAlgEquiv_symm_eps

/-- `(quotientSpanXSqAlgEquiv R).symm` sends `inl a` to the coset of `C a`. -/
@[simp, grind =]
theorem quotientSpanXSqAlgEquiv_symm_inl (a : R) :
    (quotientSpanXSqAlgEquiv R).symm (inl a) =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set R[X])) (C a) :=
  adjoinRootXSqAlgEquiv_symm_inl a

/-- Shifted first-order jet presentation `AdjoinRoot ((X - C c) ^ 2 : R[X]) ≃ₐ[R] R[ε]` at a base
point `c : R`, sending `AdjoinRoot.root ((X - C c) ^ 2)` to `inl c + ε` and `ε` to
`AdjoinRoot.root ((X - C c) ^ 2) - AdjoinRoot.of ((X - C c) ^ 2) c`. -/
noncomputable def adjoinRootSubCSqAlgEquiv (c : R) :
    AdjoinRoot ((X - C c) ^ 2 : R[X]) ≃ₐ[R] R[ε] :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom ((X - C c) ^ 2 : R[X]) (Algebra.ofId R R[ε]) (inl c + ε)
      (by
        rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
        change (inl c + ε - inl c : R[ε]) ^ 2 = 0
        rw [add_sub_cancel_left, eps_pow_two]))
    (DualNumber.lift ⟨(Algebra.ofId R (AdjoinRoot ((X - C c) ^ 2 : R[X])),
        AdjoinRoot.root ((X - C c) ^ 2 : R[X]) - AdjoinRoot.of ((X - C c) ^ 2 : R[X]) c),
      by
        change (AdjoinRoot.root ((X - C c) ^ 2 : R[X]) -
            AdjoinRoot.of ((X - C c) ^ 2 : R[X]) c) *
          (AdjoinRoot.root ((X - C c) ^ 2 : R[X]) -
            AdjoinRoot.of ((X - C c) ^ 2 : R[X]) c) = 0
        rw [← sq, ← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_sub, ← map_pow,
          AdjoinRoot.mk_self],
      fun _ ↦ Commute.all _ _⟩)
    (DualNumber.algHom_ext (by simp [Algebra.ofId_apply, algebraMap_eq_inl]))
    (AdjoinRoot.algHom_ext (by simp [Algebra.ofId_apply, AdjoinRoot.algebraMap_eq]))

/-- Explicit evaluation of `DualNumber.adjoinRootSubCSqAlgEquiv` via `AdjoinRoot.liftAlgHom`. -/
theorem adjoinRootSubCSqAlgEquiv_def (c : R) (x : AdjoinRoot ((X - C c) ^ 2 : R[X])) :
    adjoinRootSubCSqAlgEquiv c x =
      AdjoinRoot.liftAlgHom ((X - C c) ^ 2 : R[X]) (Algebra.ofId R R[ε]) (inl c + ε)
        (by
          rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
          change (inl c + ε - inl c : R[ε]) ^ 2 = 0
          rw [add_sub_cancel_left, eps_pow_two]) x :=
  rfl

/-- `adjoinRootSubCSqAlgEquiv c` sends `AdjoinRoot.root ((X - C c) ^ 2)` to `inl c + ε`. -/
@[simp, grind =]
theorem adjoinRootSubCSqAlgEquiv_root (c : R) :
    adjoinRootSubCSqAlgEquiv c (AdjoinRoot.root ((X - C c) ^ 2 : R[X])) = inl c + ε := by
  simp [adjoinRootSubCSqAlgEquiv]

/-- Under `adjoinRootSubCSqAlgEquiv c`, the class of `p` maps to `inl (p.eval c) +
inr (p.derivative.eval c)`. -/
@[simp, grind =]
theorem adjoinRootSubCSqAlgEquiv_mk (c : R) (p : R[X]) :
    adjoinRootSubCSqAlgEquiv c (AdjoinRoot.mk ((X - C c) ^ 2 : R[X]) p) =
      inl (p.eval c) + inr (p.derivative.eval c) := by
  have heval : eval₂ (Algebra.ofId R R[ε]) (inl c + ε) p = aeval (inl c + inr 1 : R[ε]) p := rfl
  rw [adjoinRootSubCSqAlgEquiv_def, AdjoinRoot.liftAlgHom_mk, heval, aeval_inl_add_inr]
  simp

/-- Scalar coordinate of `adjoinRootSubCSqAlgEquiv c (AdjoinRoot.mk ((X - C c) ^ 2) p)`. -/
theorem fst_adjoinRootSubCSqAlgEquiv_mk (c : R) (p : R[X]) :
    (adjoinRootSubCSqAlgEquiv c (AdjoinRoot.mk ((X - C c) ^ 2 : R[X]) p)).fst = p.eval c := by
  simp

/-- Infinitesimal coordinate of `adjoinRootSubCSqAlgEquiv c (AdjoinRoot.mk ((X - C c) ^ 2) p)`. -/
theorem snd_adjoinRootSubCSqAlgEquiv_mk (c : R) (p : R[X]) :
    (adjoinRootSubCSqAlgEquiv c (AdjoinRoot.mk ((X - C c) ^ 2 : R[X]) p)).snd =
      p.derivative.eval c := by
  simp

/-- `(adjoinRootSubCSqAlgEquiv c).symm` sends `ε` to
`AdjoinRoot.root ((X - C c) ^ 2) - AdjoinRoot.of ((X - C c) ^ 2) c`. -/
@[simp, grind =]
theorem adjoinRootSubCSqAlgEquiv_symm_eps (c : R) :
    (adjoinRootSubCSqAlgEquiv c).symm ε =
      AdjoinRoot.root ((X - C c) ^ 2 : R[X]) - AdjoinRoot.of ((X - C c) ^ 2 : R[X]) c := by
  simp [adjoinRootSubCSqAlgEquiv]

end Quotients

end DualNumber

/-! ### 3. Multivariate first-order directional Taylor expansion -/

namespace MvPolynomial

section Taylor

variable {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- First-order directional Taylor expansion of `p : MvPolynomial σ R` at a perturbed tuple
`i ↦ inl (a i) + inr (b i)` for an arbitrary perturbation `b : σ → A`, summed over `p.vars`. -/
theorem aeval_inl_add_inr_vars (p : MvPolynomial σ R) (a b : σ → A) :
    MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : A[ε])) p =
      inl (MvPolynomial.aeval a p) +
        inr (∑ i ∈ p.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i p) * b i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [algebraMap_eq_inl']
  | add f g ihf ihg =>
    have hf : ∑ i ∈ f.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i f) * b i =
        ∑ i ∈ f.vars ∪ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i f) * b i := by
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
    have hg : ∑ i ∈ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i g) * b i =
        ∑ i ∈ f.vars ∪ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i g) * b i := by
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
    have hfg : ∑ i ∈ (f + g).vars, MvPolynomial.aeval a (MvPolynomial.pderiv i (f + g)) * b i =
        ∑ i ∈ f.vars ∪ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i (f + g)) * b i := by
      refine Finset.sum_subset (MvPolynomial.vars_add_subset f g) fun i _ hi ↦ ?_
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
    rw [map_add, ihf, ihg, map_add, inl_add, hfg, hf, hg]
    have hsum : ∑ x ∈ f.vars ∪ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv x (f + g)) * b x =
        (∑ x ∈ f.vars ∪ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv x f) * b x) +
          ∑ x ∈ f.vars ∪ g.vars, MvPolynomial.aeval a (MvPolynomial.pderiv x g) * b x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_add, add_mul]
    rw [hsum, inr_add]
    abel
  | mul_X f j ihf =>
    rw [map_mul, ihf, MvPolynomial.aeval_X]
    ext
    · simp
    · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add]
      by_cases hA : Subsingleton A
      · exact Subsingleton.elim _ _
      · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
        have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R A)
        have hf : ∑ i ∈ f.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i f) * b i =
            ∑ i ∈ f.vars ∪ {j}, MvPolynomial.aeval a (MvPolynomial.pderiv i f) * b i := by
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
        have hX : b j =
            ∑ i ∈ f.vars ∪ {j},
              MvPolynomial.aeval a
                (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ R)) * b i := by
          have h1 : b j =
              ∑ i ∈ ({j} : Finset σ),
                MvPolynomial.aeval a
                  (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ R)) * b i := by
            rw [Finset.sum_singleton, MvPolynomial.pderiv_X_self, map_one, one_mul]
          rw [h1]
          refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
          rw [Finset.mem_singleton] at hi
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hi), map_zero, zero_mul]
        have hsub : (f * MvPolynomial.X j).vars ⊆ f.vars ∪ {j} := by
          refine (MvPolynomial.vars_mul f (MvPolynomial.X j : MvPolynomial σ R)).trans ?_
          rw [MvPolynomial.vars_X]
        have hfj : ∑ i ∈ (f * MvPolynomial.X j).vars,
              MvPolynomial.aeval a (MvPolynomial.pderiv i (f * MvPolynomial.X j)) * b i =
            ∑ i ∈ f.vars ∪ {j},
              MvPolynomial.aeval a (MvPolynomial.pderiv i (f * MvPolynomial.X j)) * b i := by
          refine Finset.sum_subset hsub fun i _ hi ↦ ?_
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
        rw [hfj, hf, Finset.sum_mul]
        nth_rw 1 [hX]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
        ring

/-- Scalar coordinate of `MvPolynomial.aeval (fun i ↦ inl (a i) + inr (b i)) p`. -/
theorem fst_aeval_inl_add_inr_vars (p : MvPolynomial σ R) (a b : σ → A) :
    (MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : A[ε])) p).fst =
      MvPolynomial.aeval a p := by
  rw [aeval_inl_add_inr_vars]
  simp

/-- Infinitesimal coordinate of `MvPolynomial.aeval (fun i ↦ inl (a i) + inr (b i)) p` summed
over `p.vars`. -/
theorem snd_aeval_inl_add_inr_vars (p : MvPolynomial σ R) (a b : σ → A) :
    (MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : A[ε])) p).snd =
      ∑ i ∈ p.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i p) * b i := by
  rw [aeval_inl_add_inr_vars]
  simp

/-- First-order directional Taylor expansion of `p : MvPolynomial σ R` along a finitely supported
perturbation `b : σ →₀ A`: the infinitesimal coordinate is the `Finsupp.sum` of directional partial
derivatives against `b`. -/
theorem aeval_inl_add_inr_finsupp (p : MvPolynomial σ R) (a : σ → A) (b : σ →₀ A) :
    MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : A[ε])) p =
      inl (MvPolynomial.aeval a p) +
        inr (b.sum fun i bi ↦ MvPolynomial.aeval a (MvPolynomial.pderiv i p) * bi) := by
  classical
  rw [aeval_inl_add_inr_vars]
  congr 1
  congr 1
  have h1 : ∑ i ∈ p.vars, MvPolynomial.aeval a (MvPolynomial.pderiv i p) * b i =
      ∑ i ∈ p.vars ∪ b.support, MvPolynomial.aeval a (MvPolynomial.pderiv i p) * b i := by
    refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
  have h2 : (b.sum fun i bi ↦ MvPolynomial.aeval a (MvPolynomial.pderiv i p) * bi) =
      ∑ i ∈ p.vars ∪ b.support, MvPolynomial.aeval a (MvPolynomial.pderiv i p) * b i := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
  exact h1.trans h2.symm

/-- Scalar coordinate of `MvPolynomial.aeval` along a finitely supported perturbation. -/
theorem fst_aeval_inl_add_inr_finsupp (p : MvPolynomial σ R) (a : σ → A) (b : σ →₀ A) :
    (MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : A[ε])) p).fst =
      MvPolynomial.aeval a p := by
  rw [aeval_inl_add_inr_finsupp]
  simp

/-- Infinitesimal coordinate of `MvPolynomial.aeval` along a finitely supported perturbation. -/
theorem snd_aeval_inl_add_inr_finsupp (p : MvPolynomial σ R) (a : σ → A) (b : σ →₀ A) :
    (MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : A[ε])) p).snd =
      b.sum fun i bi ↦ MvPolynomial.aeval a (MvPolynomial.pderiv i p) * bi := by
  rw [aeval_inl_add_inr_finsupp]
  simp

end Taylor

end MvPolynomial

/-! ### 4. Concrete non-vacuity witnesses -/

namespace DualNumber

/-- Non-vacuity witness over `ℤ`: under the shifted jet equivalence at `c = 2`, the polynomial
`X ^ 2 + 1 : ℤ[X]` maps to `5 + 4 ε : ℤ[ε]`. -/
theorem adjoinRootSubCSqAlgEquiv_int_witness :
    ∃ p : ℤ[X],
      adjoinRootSubCSqAlgEquiv (2 : ℤ) (AdjoinRoot.mk ((X - C 2) ^ 2 : ℤ[X]) p) =
        inl 5 + inr 4 := by
  refine ⟨X ^ 2 + 1, ?_⟩
  rw [adjoinRootSubCSqAlgEquiv_mk]
  ext <;> simp

end DualNumber

namespace MvPolynomial

/-- Non-vacuity witness over `ℕ` and `ℤ`: evaluating `X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℕ` at
`(2 + 5 ε, 3 + 7 ε) : Fin 2 → ℤ[ε]` yields `12 + 88 ε` (`2² · 3 = 12` and
`(2 · 2 · 3) · 5 + 2² · 7 = 88`). -/
theorem aeval_inl_add_inr_vars_nat_int_witness :
    ∃ (p : MvPolynomial (Fin 2) ℕ) (a b : Fin 2 → ℤ),
      MvPolynomial.aeval (fun i ↦ (inl (a i) + inr (b i) : ℤ[ε])) p =
        inl (12 : ℤ) + inr (88 : ℤ) := by
  let q : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1
  refine ⟨q, ![2, 3], ![5, 7], ?_⟩
  rw [aeval_inl_add_inr_vars]
  ext
  · simp [q]
  · rw [snd_add, snd_inl, snd_inr, zero_add, snd_add, snd_inl, snd_inr, zero_add]
    have hsum : ∑ i ∈ q.vars,
          MvPolynomial.aeval (![2, 3] : Fin 2 → ℤ) (MvPolynomial.pderiv i q) * (![5, 7] i) =
        ∑ i : Fin 2,
          MvPolynomial.aeval (![2, 3] : Fin 2 → ℤ) (MvPolynomial.pderiv i q) * (![5, 7] i) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
    rw [hsum, Fin.sum_univ_two]
    simp [q]

end MvPolynomial
