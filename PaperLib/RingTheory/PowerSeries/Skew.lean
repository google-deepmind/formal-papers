module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.PowerSeries.SkewFormal
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import PaperLib.Algebra.OreExtension.Basic

/-!
# Skew Formal Power Series Compatibility API, Ore Embeddings, and Abelian Rigidity

Given an associative unital semiring `R` and a semiring endomorphism `σ : R →+* R`, this module
provides the `UnivariateSkewPowerSeries σ` compatibility interface factored directly onto the
canonical carrier `Ring.SkewFormalPowerSeries R σ` from
`PaperLib.RingTheory.PowerSeries.SkewFormal`,
together with the injective pure-twist Ore-polynomial embedding `R[x; σ] ↪+* R⟦x; σ⟧`,
abelian (`Ring.IsIdempotentCentral`) idempotent rigidity corollaries, and concrete `ℤ × ℤ`
witnesses under standard Lean axioms.

## Main declarations

* `UnivariateSkewPowerSeries`, `UnivariateSkewPowerSeries.mk`, `UnivariateSkewPowerSeries.coeff`,
  `UnivariateSkewPowerSeries.ext`: compatibility alias and extensionality for
  `Ring.SkewFormalPowerSeries R σ`.
* `UnivariateSkewPowerSeries.C`, `UnivariateSkewPowerSeries.constantCoeff`,
  `UnivariateSkewPowerSeries.X`, `UnivariateSkewPowerSeries.monomial`,
  `UnivariateSkewPowerSeries.X_mul_C`, `UnivariateSkewPowerSeries.X_pow_mul_C`: scalar embedding,
  constant-term retraction, skew indeterminate, left monomials, and twisted commutation calculus.
* `UnivariateSkewPowerSeries.ringEquivPowerSeries`, `UnivariateSkewPowerSeries.ofOreExtension`,
  `UnivariateSkewPowerSeries.map`, `UnivariateSkewPowerSeries.mapRingEquiv`: canonical isomorphism
  `R⟦x; id⟧ ≃+* R⟦X⟧`, injective coefficient embedding `R[x; σ] ↪+* R⟦x; σ⟧`, and functoriality
  in intertwining homomorphisms and isomorphisms.
* `UnivariateSkewPowerSeries.invOfUnit`, `UnivariateSkewPowerSeries.isUnit_iff_coeff_zero`,
  `UnivariateSkewPowerSeries.isUnit_iff_constantCoeff`: two-sided unit inverse wrapper and
  unconditional unit criterion `IsUnit f ↔ IsUnit (f.coeff 0)`.
* `UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_central_fixed`,
  `UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_mem_center`,
  `UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_isIdempotentCentral`,
  `UnivariateSkewPowerSeries.isIdempotentCentral_of_map_idempotent`: characteristic-free central
  `σ`-fixed idempotent rigidity and induced abelianness of `UnivariateSkewPowerSeries σ`.
* `UnivariateSkewPowerSeries.prodComm_X_mul_C_ne_C_mul_X`,
  `UnivariateSkewPowerSeries.isIdempotentElem_prodComm_C_add_C_mul_X`,
  `UnivariateSkewPowerSeries.notMem_range_C_prodComm_C_add_C_mul_X`,
  `UnivariateSkewPowerSeries.sharpness_fixed_isIdempotentElem_prodComm`: concrete nontrivial
  witnesses on `ℤ × ℤ` under `RingEquiv.prodComm`.

## References

* Mohamed Louzari, *Skew polynomial rings over idempotent reflexive and abelian rings*,
  arXiv:1503.03461 (2015) (source licensed under CC0 1.0).
-/

public section

/-- Compatibility alias for the canonical skew formal power series semiring
`Ring.SkewFormalPowerSeries R σ`. -/
abbrev UnivariateSkewPowerSeries {R : Type*} [Semiring R] (σ : R →+* R) :=
  Ring.SkewFormalPowerSeries R σ

namespace UnivariateSkewPowerSeries

/-! ### 1. Carrier, Extensionality, and Semiring / Ring Aliases -/

section Semiring

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Construct a skew formal power series from its left-coefficient sequence `ℕ → R`. -/
abbrev mk (coeff : ℕ → R) : UnivariateSkewPowerSeries σ :=
  Ring.SkewFormalPowerSeries.mk coeff

/-- The sequence of left coefficients `n ↦ aₙ` of a skew formal power series `∑ n ≥ 0, aₙ xⁿ`. -/
abbrev coeff (p : UnivariateSkewPowerSeries σ) (n : ℕ) : R :=
  Ring.SkewFormalPowerSeries.coeff p n

/-- Two skew formal power series are equal if all of their left coefficients agree. -/
@[ext]
theorem ext {p q : UnivariateSkewPowerSeries σ} (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q :=
  Ring.SkewFormalPowerSeries.ext (funext h)

/-- The coefficient map `UnivariateSkewPowerSeries.coeff` is injective. -/
theorem coeff_injective : Function.Injective (coeff (σ := σ)) :=
  Ring.SkewFormalPowerSeries.coeff_injective

theorem coeff_inj {p q : UnivariateSkewPowerSeries σ} : p.coeff = q.coeff ↔ p = q :=
  Ring.SkewFormalPowerSeries.coeff_inj

theorem coeff_mk (f : ℕ → R) (n : ℕ) : (mk (σ := σ) f).coeff n = f n :=
  Ring.SkewFormalPowerSeries.coeff_mk f n

/-- Over a subsingleton semiring, `UnivariateSkewPowerSeries σ` is a subsingleton. -/
abbrev instSubsingleton [Subsingleton R] :
    Subsingleton (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instSubsingleton

/-- Zero skew formal power series. -/
abbrev instZero : Zero (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instZero

/-- Multiplicative identity `1` of `UnivariateSkewPowerSeries σ`. -/
abbrev instOne : One (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instOne

/-- Pointwise addition of skew formal power series. -/
abbrev instAdd : Add (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instAdd

/-- Pointwise `ℕ`-scalar multiplication on skew formal power series. -/
abbrev instSMulNat : SMul ℕ (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instSMulNat

/-- Canonical `ℕ`-cast into `UnivariateSkewPowerSeries σ` concentrated in degree `0`. -/
abbrev instNatCast : NatCast (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instNatCast

/-- Twisted Cauchy multiplication `(p * q)ₙ = ∑_{i + j = n} pᵢ σⁱ(qⱼ)` on
`UnivariateSkewPowerSeries σ`. -/
abbrev instMul : Mul (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instMul

theorem coeff_zero (n : ℕ) : (0 : UnivariateSkewPowerSeries σ).coeff n = 0 :=
  Ring.SkewFormalPowerSeries.coeff_zero n

theorem coeff_one (n : ℕ) : (1 : UnivariateSkewPowerSeries σ).coeff n = if n = 0 then 1 else 0 :=
  Ring.SkewFormalPowerSeries.coeff_one n

theorem coeff_one_zero : (1 : UnivariateSkewPowerSeries σ).coeff 0 = 1 :=
  Ring.SkewFormalPowerSeries.coeff_one_zero

theorem coeff_one_succ (n : ℕ) : (1 : UnivariateSkewPowerSeries σ).coeff (n + 1) = 0 :=
  Ring.SkewFormalPowerSeries.coeff_one_succ n

theorem coeff_add (p q : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_add p q n

theorem coeff_nsmul (k : ℕ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (k • p).coeff n = k • p.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_nsmul k p n

theorem coeff_natCast (k n : ℕ) :
    ((k : UnivariateSkewPowerSeries σ)).coeff n = if n = 0 then (k : R) else 0 :=
  Ring.SkewFormalPowerSeries.coeff_natCast k n

/-- Twisted Cauchy multiplication formula for the `n`-th coefficient of `p * q`. -/
theorem coeff_mul (p q : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p * q).coeff n =
      ∑ ij ∈ Finset.antidiagonal n, p.coeff ij.1 * σ^[ij.1] (q.coeff ij.2) :=
  Ring.SkewFormalPowerSeries.coeff_mul p q n

theorem coeff_mul_zero (p q : UnivariateSkewPowerSeries σ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 :=
  Ring.SkewFormalPowerSeries.coeff_mul_zero p q

/-- Additive commutative monoid structure on `UnivariateSkewPowerSeries σ`. -/
abbrev instAddCommMonoid : AddCommMonoid (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instAddCommMonoid

/-- Associative unital semiring structure on `UnivariateSkewPowerSeries σ`. -/
abbrev instSemiring : Semiring (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instSemiring

/-- Over a nontrivial semiring `R`, `UnivariateSkewPowerSeries σ` is nontrivial. -/
abbrev instNontrivial [Nontrivial R] : Nontrivial (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instNontrivial

/-- `UnivariateSkewPowerSeries σ` is a subsingleton if and only if `R` is a subsingleton. -/
protected theorem subsingleton_iff : Subsingleton (UnivariateSkewPowerSeries σ) ↔
    Subsingleton R :=
  Ring.SkewFormalPowerSeries.subsingleton_iff

/-- `UnivariateSkewPowerSeries σ` is nontrivial if and only if `R` is nontrivial. -/
protected theorem nontrivial_iff : Nontrivial (UnivariateSkewPowerSeries σ) ↔ Nontrivial R :=
  Ring.SkewFormalPowerSeries.nontrivial_iff

/-- Extracting the `n`-th left coefficient as an additive monoid homomorphism. -/
abbrev coeffAddMonoidHom (n : ℕ) : UnivariateSkewPowerSeries σ →+ R :=
  Ring.SkewFormalPowerSeries.coeffAddMonoidHom n

theorem coeffAddMonoidHom_apply (n : ℕ) (p : UnivariateSkewPowerSeries σ) :
    coeffAddMonoidHom n p = p.coeff n :=
  Ring.SkewFormalPowerSeries.coeffAddMonoidHom_apply n p

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → UnivariateSkewPowerSeries σ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  Ring.SkewFormalPowerSeries.coeff_sum s f n

end Semiring

section Ring

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- Pointwise negation of skew formal power series. -/
abbrev instNeg : Neg (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instNeg

/-- Pointwise subtraction of skew formal power series. -/
abbrev instSub : Sub (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instSub

/-- Pointwise `ℤ`-scalar multiplication on skew formal power series. -/
abbrev instSMulInt : SMul ℤ (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instSMulInt

/-- Canonical `ℤ`-cast into `UnivariateSkewPowerSeries σ` concentrated in degree `0`. -/
abbrev instIntCast : IntCast (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instIntCast

theorem coeff_neg (p : UnivariateSkewPowerSeries σ) (n : ℕ) : (-p).coeff n = -p.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_neg p n

theorem coeff_sub (p q : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p - q).coeff n = p.coeff n - q.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_sub p q n

theorem coeff_zsmul (z : ℤ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (z • p).coeff n = z • p.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_zsmul z p n

theorem coeff_intCast (z : ℤ) (n : ℕ) :
    ((z : UnivariateSkewPowerSeries σ)).coeff n = if n = 0 then (z : R) else 0 :=
  Ring.SkewFormalPowerSeries.coeff_intCast z n

/-- Additive commutative group structure on `UnivariateSkewPowerSeries σ` over a ring `R`. -/
abbrev instAddCommGroup : AddCommGroup (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instAddCommGroup

/-- Associative unital ring structure on `UnivariateSkewPowerSeries σ` over a ring `R`. -/
abbrev instRing : Ring (UnivariateSkewPowerSeries σ) :=
  Ring.SkewFormalPowerSeries.instRing

end Ring

/-! ### 2. Constants, Constant Term, Variable, Monomials, and Commutation Calculus -/

section Calculus

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Canonical constant-series ring homomorphism `C : R →+* UnivariateSkewPowerSeries σ`. -/
abbrev C : R →+* UnivariateSkewPowerSeries σ :=
  Ring.SkewFormalPowerSeries.C

/-- Explicit `mk` formula for `UnivariateSkewPowerSeries.C`. -/
theorem C_def (r : R) :
    (C r : UnivariateSkewPowerSeries σ) = mk fun n ↦ if n = 0 then r else 0 :=
  Ring.SkewFormalPowerSeries.C_def r

theorem coeff_C (r : R) (n : ℕ) :
    (C r : UnivariateSkewPowerSeries σ).coeff n = if n = 0 then r else 0 :=
  Ring.SkewFormalPowerSeries.coeff_C r n

theorem coeff_C_zero (r : R) : (C r : UnivariateSkewPowerSeries σ).coeff 0 = r :=
  Ring.SkewFormalPowerSeries.coeff_C_zero r

theorem coeff_C_succ (r : R) (n : ℕ) : (C r : UnivariateSkewPowerSeries σ).coeff (n + 1) = 0 :=
  Ring.SkewFormalPowerSeries.coeff_C_succ r n

theorem coeff_C_of_ne_zero {r : R} {n : ℕ} (hn : n ≠ 0) :
    (C r : UnivariateSkewPowerSeries σ).coeff n = 0 :=
  Ring.SkewFormalPowerSeries.coeff_C_of_ne_zero hn

/-- The constant-series embedding `UnivariateSkewPowerSeries.C` is injective. -/
theorem C_injective : Function.Injective (C (σ := σ)) :=
  Ring.SkewFormalPowerSeries.C_injective

theorem C_inj {a b : R} : (C a : UnivariateSkewPowerSeries σ) = C b ↔ a = b :=
  Ring.SkewFormalPowerSeries.C_inj

theorem C_eq_zero_iff {a : R} : (C a : UnivariateSkewPowerSeries σ) = 0 ↔ a = 0 :=
  Ring.SkewFormalPowerSeries.C_eq_zero_iff

/-- Constant-coefficient ring homomorphism `constantCoeff : UnivariateSkewPowerSeries σ →+* R`
sending `p ↦ p.coeff 0`. -/
abbrev constantCoeff : UnivariateSkewPowerSeries σ →+* R :=
  Ring.SkewFormalPowerSeries.constantCoeffRingHom σ

/-- Explicit definition of `UnivariateSkewPowerSeries.constantCoeff`. -/
theorem constantCoeff_def (p : UnivariateSkewPowerSeries σ) : constantCoeff p = p.coeff 0 := rfl

theorem constantCoeff_apply (p : UnivariateSkewPowerSeries σ) : constantCoeff p = p.coeff 0 := rfl

theorem constantCoeff_C (r : R) : constantCoeff (C r : UnivariateSkewPowerSeries σ) = r :=
  Ring.SkewFormalPowerSeries.constantCoeffRingHom_C r

theorem constantCoeff_one : constantCoeff (1 : UnivariateSkewPowerSeries σ) = 1 := rfl

theorem constantCoeff_zero : constantCoeff (0 : UnivariateSkewPowerSeries σ) = 0 := rfl

/-- The skew indeterminate `X` of `UnivariateSkewPowerSeries σ`. -/
abbrev X : UnivariateSkewPowerSeries σ :=
  Ring.SkewFormalPowerSeries.X

/-- Explicit `mk` formula for `UnivariateSkewPowerSeries.X`. -/
theorem X_def : (X : UnivariateSkewPowerSeries σ) = mk fun n ↦ if n = 1 then 1 else 0 :=
  Ring.SkewFormalPowerSeries.X_def

theorem coeff_X (n : ℕ) : (X : UnivariateSkewPowerSeries σ).coeff n = if n = 1 then 1 else 0 :=
  Ring.SkewFormalPowerSeries.coeff_X n

theorem coeff_X_zero : (X : UnivariateSkewPowerSeries σ).coeff 0 = 0 :=
  Ring.SkewFormalPowerSeries.coeff_X_zero

theorem coeff_X_one : (X : UnivariateSkewPowerSeries σ).coeff 1 = 1 :=
  Ring.SkewFormalPowerSeries.coeff_X_one

theorem constantCoeff_X : constantCoeff (X : UnivariateSkewPowerSeries σ) = 0 :=
  Ring.SkewFormalPowerSeries.constantCoeffRingHom_X

theorem X_ne_zero [Nontrivial R] : (X : UnivariateSkewPowerSeries σ) ≠ 0 :=
  Ring.SkewFormalPowerSeries.X_ne_zero

/-- Left-coefficient monomial `r xⁿ` in `UnivariateSkewPowerSeries σ`. -/
abbrev monomial (n : ℕ) (r : R) : UnivariateSkewPowerSeries σ :=
  Ring.SkewFormalPowerSeries.monomial n r

/-- Explicit `mk` formula for `UnivariateSkewPowerSeries.monomial`. -/
theorem monomial_def (n : ℕ) (r : R) :
    monomial (σ := σ) n r = mk fun m ↦ if m = n then r else 0 :=
  Ring.SkewFormalPowerSeries.monomial_def n r

theorem coeff_monomial (n : ℕ) (r : R) (m : ℕ) :
    (monomial (σ := σ) n r).coeff m = if m = n then r else 0 :=
  Ring.SkewFormalPowerSeries.coeff_monomial n r m

theorem monomial_zero_eq_C (r : R) : monomial (σ := σ) 0 r = C r :=
  Ring.SkewFormalPowerSeries.monomial_zero_eq_C r

theorem X_eq_monomial : (X : UnivariateSkewPowerSeries σ) = monomial 1 1 :=
  Ring.SkewFormalPowerSeries.X_eq_monomial

theorem coeff_C_mul (r : R) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (C r * p).coeff n = r * p.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_C_mul r p n

theorem coeff_mul_C (p : UnivariateSkewPowerSeries σ) (r : R) (n : ℕ) :
    (p * C r).coeff n = p.coeff n * σ^[n] r :=
  Ring.SkewFormalPowerSeries.coeff_mul_C p r n

theorem coeff_X_mul_zero (p : UnivariateSkewPowerSeries σ) : (X * p).coeff 0 = 0 :=
  Ring.SkewFormalPowerSeries.coeff_X_mul_zero p

theorem coeff_X_mul_succ (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (X * p).coeff (n + 1) = σ (p.coeff n) :=
  Ring.SkewFormalPowerSeries.coeff_X_mul_succ p n

theorem coeff_mul_X_zero (p : UnivariateSkewPowerSeries σ) : (p * X).coeff 0 = 0 :=
  Ring.SkewFormalPowerSeries.coeff_mul_X_zero p

theorem coeff_mul_X_succ (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (p * X).coeff (n + 1) = p.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_mul_X_succ p n

theorem X_pow_eq_monomial (k : ℕ) : (X : UnivariateSkewPowerSeries σ) ^ k = monomial k 1 :=
  Ring.SkewFormalPowerSeries.X_pow_eq_monomial k

theorem coeff_X_pow (k n : ℕ) :
    ((X : UnivariateSkewPowerSeries σ) ^ k).coeff n = if n = k then 1 else 0 :=
  Ring.SkewFormalPowerSeries.coeff_X_pow k n

/-- Left-monomial factorization `monomial n r = C r * X ^ n`. -/
theorem monomial_eq_C_mul_X_pow (n : ℕ) (r : R) :
    monomial (σ := σ) n r = C r * X ^ n :=
  Ring.SkewFormalPowerSeries.monomial_eq_C_mul_X_pow n r

theorem coeff_X_pow_mul (k : ℕ) (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (X ^ k * p).coeff n = if k ≤ n then σ^[k] (p.coeff (n - k)) else 0 :=
  Ring.SkewFormalPowerSeries.coeff_X_pow_mul p k n

theorem coeff_mul_X_pow (p : UnivariateSkewPowerSeries σ) (k n : ℕ) :
    (p * X ^ k).coeff n = if k ≤ n then p.coeff (n - k) else 0 :=
  Ring.SkewFormalPowerSeries.coeff_mul_X_pow p k n

/-- Fundamental skew commutation law `X * C a = C (σ a) * X` in `UnivariateSkewPowerSeries σ`. -/
theorem X_mul_C (a : R) : (X : UnivariateSkewPowerSeries σ) * C a = C (σ a) * X :=
  Ring.SkewFormalPowerSeries.X_mul_C a

/-- Iterated skew commutation law `X ^ n * C a = C (σ^[n] a) * X ^ n` in
`UnivariateSkewPowerSeries σ`. -/
theorem X_pow_mul_C (n : ℕ) (a : R) :
    (X : UnivariateSkewPowerSeries σ) ^ n * C a = C (σ^[n] a) * X ^ n :=
  Ring.SkewFormalPowerSeries.X_pow_mul_C n a

/-- Twisted product rule for left monomials in `UnivariateSkewPowerSeries σ`. -/
theorem monomial_mul_monomial (i j : ℕ) (a b : R) :
    monomial (σ := σ) i a * monomial j b = monomial (i + j) (a * σ^[i] b) :=
  Ring.SkewFormalPowerSeries.monomial_mul_monomial i j a b

end Calculus

/-! ### 3. Untwisted Isomorphism, Ore Extension Embedding, and Functoriality -/

section EmbeddingsAndFunctoriality

/-- When `σ = RingHom.id R`, `UnivariateSkewPowerSeries (RingHom.id R)` is canonically isomorphic
as a semiring to the ordinary univariate formal power series semiring `PowerSeries R`. -/
noncomputable abbrev ringEquivPowerSeries (R : Type*) [Semiring R] :
    UnivariateSkewPowerSeries (RingHom.id R) ≃+* PowerSeries R :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries

/-- Explicit `PowerSeries.mk` formula for `UnivariateSkewPowerSeries.ringEquivPowerSeries`. -/
theorem ringEquivPowerSeries_def (R : Type*) [Semiring R]
    (p : UnivariateSkewPowerSeries (RingHom.id R)) :
    ringEquivPowerSeries R p = PowerSeries.mk p.coeff :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries_def p

theorem coeff_ringEquivPowerSeries {R : Type*} [Semiring R]
    (p : UnivariateSkewPowerSeries (RingHom.id R)) (n : ℕ) :
    PowerSeries.coeff n (ringEquivPowerSeries R p) = p.coeff n :=
  Ring.SkewFormalPowerSeries.coeff_idEquivPowerSeries p n

theorem ringEquivPowerSeries_symm_coeff {R : Type*} [Semiring R]
    (f : PowerSeries R) (n : ℕ) :
    ((ringEquivPowerSeries R).symm f).coeff n = PowerSeries.coeff n f :=
  Ring.SkewFormalPowerSeries.coeff_idEquivPowerSeries_symm f n

theorem ringEquivPowerSeries_C {R : Type*} [Semiring R] (r : R) :
    ringEquivPowerSeries R (C r) = PowerSeries.C r :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries_C r

theorem ringEquivPowerSeries_X {R : Type*} [Semiring R] :
    ringEquivPowerSeries R X = PowerSeries.X :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries_X

theorem ringEquivPowerSeries_symm_C {R : Type*} [Semiring R] (r : R) :
    (ringEquivPowerSeries R).symm (PowerSeries.C r) = C r :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries_symm_C r

theorem ringEquivPowerSeries_symm_X {R : Type*} [Semiring R] :
    (ringEquivPowerSeries R).symm PowerSeries.X = X :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries_symm_X

theorem ringEquivPowerSeries_monomial {R : Type*} [Semiring R] (n : ℕ) (r : R) :
    ringEquivPowerSeries R (monomial n r) = PowerSeries.monomial n r :=
  Ring.SkewFormalPowerSeries.idEquivPowerSeries_monomial n r

/-- Canonical coefficient-preserving ring embedding from the pure-twist Ore extension
`TauCeti.OreExtension σ.toIntAlgHom 0` (`R[x; σ]`) into `UnivariateSkewPowerSeries σ`
(`R⟦x; σ⟧`). -/
@[expose] noncomputable def ofOreExtension {R : Type*} [Ring R] (σ : R →+* R) :
    TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) →+*
      UnivariateSkewPowerSeries σ where
  toFun p := mk p.coeff
  map_one' := ext fun n ↦ by
    change TauCeti.OreExtension.coeff 1 n = (1 : UnivariateSkewPowerSeries σ).coeff n
    rw [← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C, coeff_one]
  map_mul' p q := ext fun n ↦ by
    change TauCeti.OreExtension.coeff (p * q) n = (mk p.coeff * mk q.coeff).coeff n
    rw [coeff_mul, TauCeti.OreExtension.coeff_mul_zero_derivation]
    rfl
  map_zero' := ext fun n ↦ TauCeti.OreExtension.coeff_zero n
  map_add' p q := ext fun n ↦ TauCeti.OreExtension.coeff_add p q n

/-- Explicit coefficient-sequence formula for `UnivariateSkewPowerSeries.ofOreExtension`. -/
theorem ofOreExtension_def {R : Type*} [Ring R] (σ : R →+* R)
    (p : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) :
    ofOreExtension σ p = mk p.coeff := rfl

@[simp, grind =]
theorem coeff_ofOreExtension {R : Type*} [Ring R] (σ : R →+* R)
    (p : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom))
    (n : ℕ) :
    (ofOreExtension σ p).coeff n = p.coeff n := rfl

@[simp, grind =]
theorem ofOreExtension_C {R : Type*} [Ring R] (σ : R →+* R) (r : R) :
    ofOreExtension σ (TauCeti.OreExtension.C r) = C r :=
  ext fun n ↦ by
    rw [coeff_ofOreExtension, TauCeti.OreExtension.coeff_C, coeff_C]

@[simp, grind =]
theorem ofOreExtension_X {R : Type*} [Ring R] (σ : R →+* R) :
    ofOreExtension σ TauCeti.OreExtension.X = X :=
  ext fun n ↦ by
    rw [coeff_ofOreExtension, TauCeti.OreExtension.coeff_X, coeff_X]

@[simp, grind =]
theorem ofOreExtension_monomial {R : Type*} [Ring R] (σ : R →+* R) (n : ℕ) (r : R) :
    ofOreExtension σ (TauCeti.OreExtension.monomial n r) = monomial n r :=
  ext fun m ↦ by
    rw [coeff_ofOreExtension, TauCeti.OreExtension.coeff_monomial, coeff_monomial]
    simp only [eq_comm]

/-- The canonical ring homomorphism `UnivariateSkewPowerSeries.ofOreExtension σ` is injective. -/
theorem ofOreExtension_injective {R : Type*} [Ring R] (σ : R →+* R) :
    Function.Injective (ofOreExtension σ) := fun _ _ h ↦
  TauCeti.OreExtension.ext fun n ↦ by
    simpa only [coeff_ofOreExtension] using congr_arg (fun s ↦ s.coeff n) h

section Map

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
  {σ : R →+* R} {τ : S →+* S} {υ : T →+* T}

/-- Functorial pushforward `UnivariateSkewPowerSeries σ →+* UnivariateSkewPowerSeries τ` induced
by a semiring homomorphism `φ : R →+* S` satisfying the intertwining identity
`φ.comp σ = τ.comp φ`. -/
@[expose] def map (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) :
    UnivariateSkewPowerSeries σ →+* UnivariateSkewPowerSeries τ :=
  Ring.SkewFormalPowerSeries.mapRingHom φ (fun r ↦ congr_arg (fun f : R →+* S ↦ f r) hφ)

/-- Explicit coefficientwise formula for `UnivariateSkewPowerSeries.map`. -/
theorem map_def (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) (p : UnivariateSkewPowerSeries σ) :
    map φ hφ p = mk fun n ↦ φ (p.coeff n) := rfl

@[simp, grind =]
theorem coeff_map (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ)
    (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (map φ hφ p).coeff n = φ (p.coeff n) := rfl

@[simp, grind =]
theorem map_C (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) (r : R) :
    map φ hφ (C r) = C (φ r) :=
  Ring.SkewFormalPowerSeries.mapRingHom_C φ _ r

@[simp, grind =]
theorem map_X (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) :
    map φ hφ X = X :=
  Ring.SkewFormalPowerSeries.mapRingHom_X φ _

@[simp, grind =]
theorem map_monomial (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) (n : ℕ) (r : R) :
    map φ hφ (monomial n r) = monomial n (φ r) :=
  Ring.SkewFormalPowerSeries.mapRingHom_monomial φ _ n r

@[simp, grind =]
theorem constantCoeff_map (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ)
    (p : UnivariateSkewPowerSeries σ) :
    constantCoeff (map φ hφ p) = φ (constantCoeff p) := rfl

@[simp, grind =]
theorem map_id :
    map (σ := σ) (τ := σ) (RingHom.id R) rfl = RingHom.id (UnivariateSkewPowerSeries σ) := by
  ext p n
  rfl

theorem map_comp (ψ : S →+* T) (hψ : ψ.comp τ = υ.comp ψ)
    (φ : R →+* S) (hφ : φ.comp σ = τ.comp φ) :
    (map ψ hψ).comp (map φ hφ) =
      map (ψ.comp φ)
        (by rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hψ, RingHom.comp_assoc]) := by
  ext p n
  rfl

theorem map_injective {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (hinj : Function.Injective φ) :
    Function.Injective (map φ hφ) :=
  Ring.SkewFormalPowerSeries.mapRingHom_injective _ hinj

theorem map_surjective {φ : R →+* S} (hφ : φ.comp σ = τ.comp φ) (hsurj : Function.Surjective φ) :
    Function.Surjective (map φ hφ) :=
  Ring.SkewFormalPowerSeries.mapRingHom_surjective _ hsurj

/-- Semiring isomorphism `UnivariateSkewPowerSeries σ ≃+* UnivariateSkewPowerSeries τ` induced by
a semiring isomorphism `e : R ≃+* S` intertwining `σ` and `τ`. -/
@[expose] def mapRingEquiv (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    UnivariateSkewPowerSeries σ ≃+* UnivariateSkewPowerSeries τ :=
  Ring.SkewFormalPowerSeries.mapRingEquiv e (fun r ↦ congr_arg (fun f : R →+* S ↦ f r) he)

/-- Explicit description of `UnivariateSkewPowerSeries.mapRingEquiv` via
`UnivariateSkewPowerSeries.map`. -/
theorem mapRingEquiv_def (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (p : UnivariateSkewPowerSeries σ) :
    mapRingEquiv e he p = map e.toRingHom he p := rfl

@[simp, grind =]
theorem coeff_mapRingEquiv (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (p : UnivariateSkewPowerSeries σ) (n : ℕ) :
    (mapRingEquiv e he p).coeff n = e (p.coeff n) := rfl

@[simp, grind =]
theorem coeff_mapRingEquiv_symm (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (q : UnivariateSkewPowerSeries τ) (n : ℕ) :
    ((mapRingEquiv e he).symm q).coeff n = e.symm (q.coeff n) := rfl

@[simp, grind =]
theorem mapRingEquiv_C (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) (r : R) :
    mapRingEquiv e he (C r) = C (e r) :=
  Ring.SkewFormalPowerSeries.mapRingEquiv_C e _ r

@[simp, grind =]
theorem mapRingEquiv_X (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    mapRingEquiv e he X = X :=
  Ring.SkewFormalPowerSeries.mapRingEquiv_X e _

@[simp, grind =]
theorem mapRingEquiv_symm_C (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom)
    (s : S) :
    (mapRingEquiv e he).symm (C s) = C (e.symm s) :=
  Ring.SkewFormalPowerSeries.mapRingEquiv_symm_C e _ s

@[simp, grind =]
theorem mapRingEquiv_symm_X (e : R ≃+* S) (he : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (mapRingEquiv e he).symm X = X :=
  Ring.SkewFormalPowerSeries.mapRingEquiv_symm_X e _

@[simp, grind =]
theorem mapRingEquiv_refl :
    mapRingEquiv (σ := σ) (τ := σ) (RingEquiv.refl R) rfl =
      RingEquiv.refl (UnivariateSkewPowerSeries σ) :=
  RingEquiv.ext fun _ ↦ rfl

end Map

end EmbeddingsAndFunctoriality

/-! ### 4. Unconditional Two-Sided Unit Criterion and Central `σ`-Fixed Idempotent Rigidity -/

section Units

section SemiringUnits

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- Over any semiring `R`, if `f : UnivariateSkewPowerSeries σ` is a two-sided unit, then
`f.coeff 0` is a two-sided unit in `R`. -/
theorem isUnit_coeff_zero_of_isUnit {f : UnivariateSkewPowerSeries σ} (hf : IsUnit f) :
    IsUnit (f.coeff 0) :=
  hf.map (constantCoeff (σ := σ))

end SemiringUnits

section RingUnits

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- Explicit two-sided inverse series of `f : UnivariateSkewPowerSeries σ` given a unit `u : Rˣ`
witnessing `f.coeff 0 = u`. -/
@[expose] def invOfUnit (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    UnivariateSkewPowerSeries σ :=
  Ring.SkewFormalPowerSeries.invAux (↑u⁻¹ : R) f

@[simp, grind =]
theorem coeff_invOfUnit_zero (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    (invOfUnit f u).coeff 0 = ↑u⁻¹ :=
  Ring.SkewFormalPowerSeries.coeff_invAux_zero (↑u⁻¹ : R) f

@[grind =]
theorem constantCoeff_invOfUnit (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    constantCoeff (invOfUnit f u) = ↑u⁻¹ :=
  coeff_invOfUnit_zero f u

theorem coeff_invOfUnit_succ (f : UnivariateSkewPowerSeries σ) (u : Rˣ) (n : ℕ) :
    (invOfUnit f u).coeff (n + 1) =
      -(↑u⁻¹ : R) * ∑ i ∈ Finset.range (n + 1),
        f.coeff (i + 1) * σ^[i + 1] ((invOfUnit f u).coeff (n - i)) := by
  change (Ring.SkewFormalPowerSeries.invAux (↑u⁻¹ : R) f).coeff (n + 1) = _
  rw [Ring.SkewFormalPowerSeries.coeff_invAux_succ, Finset.Nat.sum_antidiagonal_succ]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add]
  have hsum :
      (∑ p ∈ Finset.antidiagonal n,
          if p.2 < n + 1 then
            Ring.SkewFormalPowerSeries.coeff f (p.1 + 1) * σ^[p.1 + 1]
              (Ring.SkewFormalPowerSeries.coeff
                (Ring.SkewFormalPowerSeries.invAux (↑u⁻¹ : R) f) p.2)
          else 0) =
        ∑ p ∈ Finset.antidiagonal n,
          Ring.SkewFormalPowerSeries.coeff f (p.1 + 1) * σ^[p.1 + 1]
            (Ring.SkewFormalPowerSeries.coeff
              (Ring.SkewFormalPowerSeries.invAux (↑u⁻¹ : R) f) p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    have hp2 : p.2 < n + 1 := by omega
    simp only [hp2, ↓reduceIte]
  rw [hsum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.SkewFormalPowerSeries.coeff f (i + 1) * σ^[i + 1]
      (Ring.SkewFormalPowerSeries.coeff
        (Ring.SkewFormalPowerSeries.invAux (↑u⁻¹ : R) f) j)) n]
  rfl

/-- Explicit recursive characterization of `UnivariateSkewPowerSeries.invOfUnit`. -/
theorem invOfUnit_def (f : UnivariateSkewPowerSeries σ) (u : Rˣ) :
    (invOfUnit f u).coeff 0 = ↑u⁻¹ ∧
      ∀ n : ℕ, (invOfUnit f u).coeff (n + 1) =
        -(↑u⁻¹ : R) * ∑ i ∈ Finset.range (n + 1),
          f.coeff (i + 1) * σ^[i + 1] ((invOfUnit f u).coeff (n - i)) :=
  ⟨coeff_invOfUnit_zero f u, coeff_invOfUnit_succ f u⟩

/-- Right-inverse identity `f * invOfUnit f u = 1` whenever `f.coeff 0 = u`. -/
@[simp, grind =]
theorem mul_invOfUnit (f : UnivariateSkewPowerSeries σ) (u : Rˣ) (hu : f.coeff 0 = u) :
    f * invOfUnit f u = 1 :=
  Ring.SkewFormalPowerSeries.mul_invAux_eq_one
    (by rw [show Ring.SkewFormalPowerSeries.coeff f 0 = ↑u from hu, Units.mul_inv])

/-- Left-inverse identity `invOfUnit f u * f = 1` whenever `f.coeff 0 = u`, proved unconditionally
without any injectivity or surjectivity hypothesis on `σ`. -/
@[simp, grind =]
theorem invOfUnit_mul (f : UnivariateSkewPowerSeries σ) (u : Rˣ) (hu : f.coeff 0 = u) :
    invOfUnit f u * f = 1 :=
  Ring.SkewFormalPowerSeries.invAux_mul_eq_one
    (by rw [show Ring.SkewFormalPowerSeries.coeff f 0 = ↑u from hu, Units.mul_inv])
    (by rw [show Ring.SkewFormalPowerSeries.coeff f 0 = ↑u from hu, Units.inv_mul])

/-- **Unconditional Two-Sided Unit Criterion**: over any associative unital ring `R` and any ring
endomorphism `σ : R →+* R`, a skew formal power series `f : UnivariateSkewPowerSeries σ` is a
two-sided unit if and only if its degree-`0` coefficient `f.coeff 0` is a two-sided unit in `R`. -/
@[grind =]
theorem isUnit_iff_coeff_zero {f : UnivariateSkewPowerSeries σ} :
    IsUnit f ↔ IsUnit (f.coeff 0) :=
  Ring.SkewFormalPowerSeries.isUnit_iff_constantCoeff

/-- Reformulation of `UnivariateSkewPowerSeries.isUnit_iff_coeff_zero` via
`UnivariateSkewPowerSeries.constantCoeff`. -/
@[grind =]
theorem isUnit_iff_constantCoeff {f : UnivariateSkewPowerSeries σ} :
    IsUnit f ↔ IsUnit (constantCoeff f) :=
  Ring.SkewFormalPowerSeries.isUnit_iff_constantCoeff

end RingUnits

end Units

section Idempotents

section SemiringIdempotents

variable {R : Type*} [Semiring R] {σ : R →+* R}

/-- The constant coefficient of an idempotent skew power series is idempotent in `R`. -/
theorem isIdempotentElem_coeff_zero {p : UnivariateSkewPowerSeries σ} (hp : IsIdempotentElem p) :
    IsIdempotentElem (p.coeff 0) :=
  Ring.SkewFormalPowerSeries.isIdempotentElem_coeff_zero hp

theorem isIdempotentElem_C_iff {e : R} :
    IsIdempotentElem (C e : UnivariateSkewPowerSeries σ) ↔ IsIdempotentElem e :=
  Ring.SkewFormalPowerSeries.isIdempotentElem_C_iff

/-- A scalar `r : R` that commutes with every element of `R` and is fixed by `σ` embeds via `C`
into the center of `UnivariateSkewPowerSeries σ`. -/
theorem commute_C_of_commute_of_fixed {r : R} (hc : ∀ s : R, Commute r s) (hfix : σ r = r)
    (q : UnivariateSkewPowerSeries σ) : Commute (C r) q :=
  Ring.SkewFormalPowerSeries.commute_C_of_commute_of_fixed hc hfix q

end SemiringIdempotents

section RingIdempotents

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- **Central `σ`-Fixed Idempotent Rigidity**: over any associative unital ring `R` (of arbitrary
characteristic) and any ring endomorphism `σ : R →+* R`, if `p : UnivariateSkewPowerSeries σ` is
idempotent and its constant term `p.coeff 0` commutes with every element of `R` and satisfies
`σ (p.coeff 0) = p.coeff 0`, then `p = C (p.coeff 0)`. -/
theorem isIdempotentElem_eq_C_of_central_fixed {p : UnivariateSkewPowerSeries σ}
    (hp : IsIdempotentElem p) (hc : ∀ r : R, Commute (p.coeff 0) r)
    (hfix : σ (p.coeff 0) = p.coeff 0) :
    p = C (p.coeff 0) :=
  Ring.SkewFormalPowerSeries.isIdempotentElem_eq_C_of_central_fixed hp hc hfix

/-- Central `σ`-fixed idempotent rigidity phrased via membership `p.coeff 0 ∈ Subring.center R`. -/
theorem isIdempotentElem_eq_C_of_mem_center {p : UnivariateSkewPowerSeries σ}
    (hp : IsIdempotentElem p) (hc : p.coeff 0 ∈ Subring.center R)
    (hfix : σ (p.coeff 0) = p.coeff 0) :
    p = C (p.coeff 0) :=
  Ring.SkewFormalPowerSeries.isIdempotentElem_eq_C_of_mem_center hp hc hfix

/-- Over an abelian (`Ring.IsIdempotentCentral`) ring `R`, every idempotent skew power series
`p : UnivariateSkewPowerSeries σ` whose constant term is fixed by `σ` equals `C (p.coeff 0)`. -/
theorem isIdempotentElem_eq_C_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {p : UnivariateSkewPowerSeries σ} (hp : IsIdempotentElem p)
    (hfix : σ (p.coeff 0) = p.coeff 0) :
    p = C (p.coeff 0) :=
  isIdempotentElem_eq_C_of_central_fixed hp
    (Ring.IsIdempotentCentral.commute_of_isIdempotentElem (isIdempotentElem_coeff_zero hp)) hfix

/-- If `R` is abelian (`Ring.IsIdempotentCentral R`) and `σ` fixes every idempotent of `R`, then
`UnivariateSkewPowerSeries σ` is also abelian
(`Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ)`). -/
theorem isIdempotentCentral_of_map_idempotent [Ring.IsIdempotentCentral R]
    (hσ : ∀ e : R, IsIdempotentElem e → σ e = e) :
    Ring.IsIdempotentCentral (UnivariateSkewPowerSeries σ) where
  mem_center_of_isIdempotentElem {p} hp := by
    have he₀ : IsIdempotentElem (p.coeff 0) := isIdempotentElem_coeff_zero hp
    have hpC : p = C (p.coeff 0) := isIdempotentElem_eq_C_of_isIdempotentCentral hp (hσ _ he₀)
    rw [hpC]
    exact Subsemiring.mem_center_iff.mpr fun q ↦
      (commute_C_of_commute_of_fixed
        (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he₀) (hσ _ he₀) q).symm.eq

end RingIdempotents

end Idempotents

/-! ### 5. Concrete Nontrivial Witnesses and Sharpness on `ℤ × ℤ` -/

section Witnesses

/-- Over the nontrivial commutative ring `ℤ × ℤ` equipped with the coordinate-swap automorphism
`σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, `X` and `C (1, 0)` fail to commute in
`UnivariateSkewPowerSeries σ`: `X * C (1, 0) ≠ C (1, 0) * X`. -/
theorem prodComm_X_mul_C_ne_C_mul_X :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    (X : UnivariateSkewPowerSeries σ) * C (1, 0) ≠ C (1, 0) * X := by
  intro σ h
  rw [X_mul_C] at h
  have h1 := congr_arg (fun p ↦ (p.coeff 1).1) h
  simp only [coeff_C_mul, coeff_X, ↓reduceIte, mul_one] at h1
  exact zero_ne_one h1

/-- On `ℤ × ℤ` with `σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, the degree-`1` series
`C (1, 0) + C (1, 0) * X` is idempotent in `UnivariateSkewPowerSeries σ`. -/
theorem isIdempotentElem_prodComm_C_add_C_mul_X :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    IsIdempotentElem ((C (1, 0) + C (1, 0) * X : UnivariateSkewPowerSeries σ)) := by
  intro σ
  have he : ((1, 0) : ℤ × ℤ) * (1, 0) = (1, 0) := Prod.ext (mul_one 1) (mul_zero 0)
  have horth : ((1, 0) : ℤ × ℤ) * σ (1, 0) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  have hCX : (C ((1, 0) : ℤ × ℤ) * X : UnivariateSkewPowerSeries σ) * C (1, 0) = 0 := by
    rw [mul_assoc, X_mul_C, ← mul_assoc, ← map_mul, horth, map_zero, zero_mul]
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, ← map_mul, he, ← mul_assoc, ← map_mul, he,
    hCX, ← mul_assoc (C (1, 0) * X), hCX, zero_mul, add_zero, add_zero]

/-- On `ℤ × ℤ` with `σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, the idempotent series
`C (1, 0) + C (1, 0) * X` does not belong to `Set.range C`. -/
theorem notMem_range_C_prodComm_C_add_C_mul_X :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    (C (1, 0) + C (1, 0) * X : UnivariateSkewPowerSeries σ) ∉ Set.range C := by
  rintro σ ⟨r, hr⟩
  have h1 := congr_arg (fun p ↦ (p.coeff 1).1) hr
  simp only [coeff_C, Nat.one_ne_zero, ↓reduceIte, Prod.fst_zero, coeff_add, coeff_C_mul,
    coeff_X, mul_one, zero_add] at h1
  exact zero_ne_one h1

/-- Sharpness of the `σ`-fixedness hypothesis `σ (p.coeff 0) = p.coeff 0` in
`UnivariateSkewPowerSeries.isIdempotentElem_eq_C_of_central_fixed`: over the nontrivial commutative
ring `ℤ × ℤ` with `σ = (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom`, the series
`p = C (1, 0) + C (1, 0) * X` has central idempotent constant term `(1, 0)` not fixed by `σ`, and
is a nonconstant idempotent (`p ∉ Set.range C`). -/
theorem sharpness_fixed_isIdempotentElem_prodComm :
    let σ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    let p : UnivariateSkewPowerSeries σ := C (1, 0) + C (1, 0) * X
    Nontrivial (UnivariateSkewPowerSeries σ) ∧
      Ring.IsIdempotentCentral (ℤ × ℤ) ∧
      (∀ r : ℤ × ℤ, Commute (p.coeff 0) r) ∧
      σ (p.coeff 0) ≠ p.coeff 0 ∧
      IsIdempotentElem p ∧
      p ∉ Set.range C := by
  intro σ p
  refine ⟨inferInstance, inferInstance, fun r ↦ mul_comm _ r, ?_,
    isIdempotentElem_prodComm_C_add_C_mul_X, notMem_range_C_prodComm_C_add_C_mul_X⟩
  intro hfix
  have hp0 : p.coeff 0 = (1, 0) := by
    change (C (1, 0) + C (1, 0) * X : UnivariateSkewPowerSeries σ).coeff 0 = (1, 0)
    rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero]
  rw [hp0] at hfix
  exact zero_ne_one (congr_arg Prod.fst hfix)

end Witnesses

end UnivariateSkewPowerSeries
