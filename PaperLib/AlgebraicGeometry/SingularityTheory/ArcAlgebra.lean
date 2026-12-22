/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.HasseSchmidt
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Infinite Hasse–Schmidt Derivations and Universal Formal Arc Algebras

Over any commutative ring $k$ and commutative $k$-algebra $A$, this module constructs infinite
Hasse–Schmidt derivations $\mathrm{HS}^\infty_k(A, R)$ and the universal formal arc algebra
$\mathrm{HS}^\infty_{A/k}$, proves its universal bijection with formal power series homomorphisms
$\mathrm{Hom}_{\mathsf{Alg}_k}(A, R\llbracket t \rrbracket)$ and compatibility with localization
away from an element, constructs the canonical transition maps
$\iota_m : \mathrm{HS}^m_{A/k} \to \mathrm{HS}^\infty_{A/k}$, and identifies the formal arc
algebra of a polynomial ring.

## Main declarations
* `Algebra.InfiniteHasseSchmidtDeriv`, `Algebra.InfiniteHasseSchmidtDeriv.toPowerSeriesAlgHom`,
  `Algebra.InfiniteHasseSchmidtDeriv.ofPowerSeriesAlgHom`
* `Algebra.ArcAlgebra`, `Algebra.ArcAlgebra.arcGen`, `Algebra.ArcAlgebra.map`
* `Algebra.ArcAlgebra.algHomEquivDeriv`, `Algebra.ArcAlgebra.derivEquivAlgHomPowerSeries`,
  `Algebra.ArcAlgebra.algHomEquivPowerSeries`
* `Algebra.ArcAlgebra.isLocalization_away`, `Algebra.ArcAlgebra.localizationAwayEquiv`,
  `Algebra.ArcAlgebra.mvPolynomialEquiv`, `Algebra.ArcAlgebra.instIsDomainMvPolynomial`
* `Algebra.HasseSchmidtAlgebra.toArcAlgebra`, `Algebra.HasseSchmidtAlgebra.truncComp_surjective`,
  `Algebra.HasseSchmidtAlgebra.truncComp_bijective`,
  `Algebra.HasseSchmidtAlgebra.derivationEquivTruncFiber`,
  `Algebra.HasseSchmidtAlgebra.mvPolynomialEquiv`,
  `Algebra.HasseSchmidtAlgebra.quotientSpanRangeEquiv`,
  `Algebra.HasseSchmidtAlgebra.mvPolynomialQuotientEquiv`,
  `Algebra.HasseSchmidtAlgebra.jetPoly_last_eq`
-/

@[expose] public section

noncomputable section
open Polynomial

universe u v

namespace Algebra
/-- An infinite-order Hasse–Schmidt derivation from `A` to `R` over `k`. -/
@[ext]
structure InfiniteHasseSchmidtDeriv (k : Type*) [CommRing k] (A R : Type*)
    [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] where
  /-- Component `k`-linear maps `D_0, D_1, … : A →ₗ[k] R`. -/
  toFun : ℕ → A →ₗ[k] R
  /-- Normalization `D_0(1) = 1`. -/
  map_one_zero' : toFun 0 1 = 1
  /-- Vanishing `D_{j+1}(1) = 0` for all `j : ℕ`. -/
  map_one_succ' : ∀ j : ℕ, toFun (j + 1) 1 = 0
  /-- Higher-order Leibniz identity `D_i(ab) = ∑_{p+q=i} D_p(a) D_q(b)`. -/
  map_mul' : ∀ (i : ℕ) (a b : A),
    toFun i (a * b) = ∑ pq ∈ Finset.antidiagonal i, toFun pq.1 a * toFun pq.2 b

namespace InfiniteHasseSchmidtDeriv
variable {k A B R S : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
/-- Coercion of an infinite Hasse–Schmidt derivation to its sequence of `k`-linear maps. -/
instance instCoeFun : CoeFun (InfiniteHasseSchmidtDeriv k A R) (fun _ ↦ ℕ → A →ₗ[k] R) :=
  ⟨InfiniteHasseSchmidtDeriv.toFun⟩

/-- Evaluation of a constructed `InfiniteHasseSchmidtDeriv` recovers its linear-map sequence. -/
@[simp] theorem mk_apply (f : ℕ → A →ₗ[k] R) (h₀ h₁ hm) (i : ℕ) :
    (⟨f, h₀, h₁, hm⟩ : InfiniteHasseSchmidtDeriv k A R) i = f i := rfl

/-- Two infinite Hasse–Schmidt derivations are equal iff they agree at every index and element. -/
@[ext] theorem ext_apply {D₁ D₂ : InfiniteHasseSchmidtDeriv k A R}
    (h : ∀ (i : ℕ) (a : A), D₁ i a = D₂ i a) : D₁ = D₂ :=
  InfiniteHasseSchmidtDeriv.ext (funext fun i ↦ LinearMap.ext (h i))

/-- Normalization `D 0 1 = 1` for an infinite Hasse–Schmidt derivation. -/
@[simp, grind =] theorem apply_one_zero (D : InfiniteHasseSchmidtDeriv k A R) : D 0 1 = 1 :=
  D.map_one_zero'

/-- Higher components `D (j + 1)` of an infinite Hasse–Schmidt derivation vanish at `1`. -/
@[simp, grind =] theorem apply_one_succ (D : InfiniteHasseSchmidtDeriv k A R) (j : ℕ) :
    D (j + 1) 1 = 0 := D.map_one_succ' j

/-- Degree-`0` component `D 0` preserves `k`-scalars. -/
@[simp, grind =] theorem apply_algebraMap_zero (D : InfiniteHasseSchmidtDeriv k A R) (c : k) :
    D 0 (algebraMap k A c) = algebraMap k R c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one_zero, Algebra.algebraMap_eq_smul_one]

/-- Higher components `D (j + 1)` annihilate `k`-scalars. -/
@[simp, grind =] theorem apply_algebraMap_succ (D : InfiniteHasseSchmidtDeriv k A R) (j : ℕ)
    (c : k) : D (j + 1) (algebraMap k A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one_succ, smul_zero]

/-- Higher-order Leibniz product rule `D i (a * b) = ∑_{p+q=i} D p a * D q b`. -/
@[grind =] theorem apply_mul (D : InfiniteHasseSchmidtDeriv k A R) (i : ℕ) (a b : A) :
    D i (a * b) = ∑ pq ∈ Finset.antidiagonal i, D pq.1 a * D pq.2 b := D.map_mul' i a b

/-- The degree-`0` component `D 0` is multiplicative. -/
theorem apply_zero_mul (D : InfiniteHasseSchmidtDeriv k A R) (a b : A) :
    D 0 (a * b) = D 0 a * D 0 b := by
  rw [apply_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- The `0`-th component of an infinite Hasse–Schmidt derivation as a `k`-algebra homomorphism. -/
def zeroAlgHom (D : InfiniteHasseSchmidtDeriv k A R) : A →ₐ[k] R where
  toFun a := D 0 a
  map_one' := D.apply_one_zero
  map_mul' := D.apply_zero_mul
  map_zero' := map_zero (D 0)
  map_add' := map_add (D 0)
  commutes' := D.apply_algebraMap_zero

/-- Evaluation of `D.zeroAlgHom` at `a` equals `D 0 a`. -/
@[simp, grind =] theorem zeroAlgHom_apply (D : InfiniteHasseSchmidtDeriv k A R) (a : A) :
    D.zeroAlgHom a = D 0 a := rfl

/-- Postcomposition of an infinite Hasse–Schmidt derivation with a `k`-algebra map `R →ₐ[k] S`. -/
def compAlgHom (D : InfiniteHasseSchmidtDeriv k A R) (f : R →ₐ[k] S) :
    InfiniteHasseSchmidtDeriv k A S where
  toFun i := f.toLinearMap.comp (D i)
  map_one_zero' := by simp
  map_one_succ' j := by simp
  map_mul' i a b := by simp [apply_mul, map_sum]

/-- Componentwise evaluation of `D.compAlgHom f`. -/
@[simp, grind =] theorem compAlgHom_apply (D : InfiniteHasseSchmidtDeriv k A R) (f : R →ₐ[k] S)
    (i : ℕ) (a : A) : D.compAlgHom f i a = f (D i a) := rfl

/-- Precomposition of an infinite Hasse–Schmidt derivation with a `k`-algebra map `A →ₐ[k] B`. -/
def precompAlgHom (D : InfiniteHasseSchmidtDeriv k B R) (g : A →ₐ[k] B) :
    InfiniteHasseSchmidtDeriv k A R where
  toFun i := (D i).comp g.toLinearMap
  map_one_zero' := by simp
  map_one_succ' j := by simp
  map_mul' i a b := by simp [apply_mul]

/-- Componentwise evaluation of `D.precompAlgHom g`. -/
@[simp, grind =] theorem precompAlgHom_apply (D : InfiniteHasseSchmidtDeriv k B R) (g : A →ₐ[k] B)
    (i : ℕ) (a : A) : D.precompAlgHom g i a = D i (g a) := rfl

/-- Truncation of an infinite Hasse–Schmidt derivation to order `m`. -/
def toOrder (m : ℕ) (D : InfiniteHasseSchmidtDeriv k A R) : HasseSchmidtDeriv k m A R where
  toFun i := D i
  map_one_zero' := D.apply_one_zero
  map_one_succ' j := D.apply_one_succ j
  map_mul' i a b := (D.apply_mul i a b).trans
    (sum_finAntidiag_eq_sum_antidiagonal i fun p q ↦ D p a * D q b).symm

/-- Componentwise evaluation of `D.toOrder m`. -/
@[simp, grind =] theorem toOrder_apply (m : ℕ) (D : InfiniteHasseSchmidtDeriv k A R)
    (i : Fin (m + 1)) (a : A) : D.toOrder m i a = D i a := rfl

/-- Formal power series homomorphism `A →ₐ[k] R⟦X⟧` attached to `D ∈ HS^∞_k(A, R)`. -/
def toPowerSeriesAlgHom (D : InfiniteHasseSchmidtDeriv k A R) : A →ₐ[k] PowerSeries R where
  toFun a := PowerSeries.mk fun i ↦ D i a
  map_one' := PowerSeries.ext fun i ↦ by cases i <;> simp
  map_mul' a b := PowerSeries.ext fun i ↦ by simp [PowerSeries.coeff_mul, D.apply_mul]
  map_zero' := PowerSeries.ext fun i ↦ by simp
  map_add' a b := PowerSeries.ext fun i ↦ by simp
  commutes' c := PowerSeries.ext fun i ↦ by
    rw [PowerSeries.coeff_mk, IsScalarTower.algebraMap_apply k R (PowerSeries R),
      PowerSeries.algebraMap_apply]
    cases i <;> simp

/-- The `i`-th power series coefficient of `D.toPowerSeriesAlgHom a` equals `D i a`. -/
@[simp, grind =] theorem coeff_toPowerSeriesAlgHom (D : InfiniteHasseSchmidtDeriv k A R)
    (i : ℕ) (a : A) : PowerSeries.coeff i (D.toPowerSeriesAlgHom a) = D i a :=
  PowerSeries.coeff_mk i fun j ↦ D j a

/-- Infinite Hasse–Schmidt derivation extracted from a `k`-algebra map `A →ₐ[k] R⟦X⟧`. -/
def ofPowerSeriesAlgHom (ψ : A →ₐ[k] PowerSeries R) : InfiniteHasseSchmidtDeriv k A R where
  toFun i := ((PowerSeries.coeff (R := R) i).restrictScalars k).comp ψ.toLinearMap
  map_one_zero' := by simp
  map_one_succ' j := by simp
  map_mul' i a b := by simp [PowerSeries.coeff_mul]

/-- Componentwise evaluation of `ofPowerSeriesAlgHom ψ` extracts power series coefficients. -/
@[simp, grind =] theorem ofPowerSeriesAlgHom_apply (ψ : A →ₐ[k] PowerSeries R) (i : ℕ) (a : A) :
    ofPowerSeriesAlgHom ψ i a = PowerSeries.coeff i (ψ a) := rfl

end InfiniteHasseSchmidtDeriv

/-- Defining polynomial relations of `HS^∞_{A/k}`. -/
inductive ArcRel (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A] :
    MvPolynomial (A × ℕ) k → Prop
  /-- Additivity relation `X(a + b, i) - X(a, i) - X(b, i)`. -/
  | add (a b : A) (i : ℕ) :
      ArcRel k A (MvPolynomial.X (a + b, i) - MvPolynomial.X (a, i) - MvPolynomial.X (b, i))
  /-- Scalar-linearity relation `X(c • a, i) - c • X(a, i)`. -/
  | smul (c : k) (a : A) (i : ℕ) :
      ArcRel k A (MvPolynomial.X (c • a, i) - c • MvPolynomial.X (a, i))
  /-- Higher-order Leibniz relation `X(a * b, i) - ∑_{p+q=i} X(a, p) * X(b, q)`. -/
  | mul (a b : A) (i : ℕ) : ArcRel k A
        (MvPolynomial.X (a * b, i) -
          ∑ pq ∈ Finset.antidiagonal i, MvPolynomial.X (a, pq.1) * MvPolynomial.X (b, pq.2))
  /-- Degree-`0` unit normalization relation `X(1, 0) - 1`. -/
  | one_zero : ArcRel k A (MvPolynomial.X (1, 0) - 1)
  /-- Higher-degree unit vanishing relation `X(1, j + 1)`. -/
  | one_succ (j : ℕ) : ArcRel k A (MvPolynomial.X (1, j + 1))

/-- Defining ideal of `HS^∞_{A/k}`. -/
def arcIdeal (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A] :
    Ideal (MvPolynomial (A × ℕ) k) := Ideal.span {p | ArcRel k A p}

/-- The universal formal arc algebra `HS^∞_{A/k}`. -/
def ArcAlgebra (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] :
    Type (max u v) := MvPolynomial (A × ℕ) k ⧸ arcIdeal k A

namespace ArcAlgebra
variable {k : Type*} [CommRing k] {A B C R S : Type*}
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
section Struct
variable (k A)
/-- Commutative ring structure on `HS^∞_{A/k}`. -/
instance instCommRing : CommRing (ArcAlgebra k A) :=
  inferInstanceAs (CommRing (MvPolynomial (A × ℕ) k ⧸ arcIdeal k A))

/-- Canonical `k`-algebra structure on `HS^∞_{A/k}`. -/
instance instAlgebraBase : Algebra k (ArcAlgebra k A) :=
  inferInstanceAs (Algebra k (MvPolynomial (A × ℕ) k ⧸ arcIdeal k A))

/-- The universal `i`-th arc coordinate `a^{(i)} ∈ HS^∞_{A/k}`. -/
def arcGen (i : ℕ) (a : A) : ArcAlgebra k A :=
  Ideal.Quotient.mkₐ k (arcIdeal k A) (MvPolynomial.X (a, i))
end Struct
/-- Definitional unfolding of `arcGen` as a quotient class of `MvPolynomial.X (a, i)`. -/
theorem arcGen_def (i : ℕ) (a : A) :
    arcGen k A i a = Ideal.Quotient.mk (arcIdeal k A) (MvPolynomial.X (a, i)) := rfl

private theorem mk_eq_zero_of_rel {p : MvPolynomial (A × ℕ) k} (hp : ArcRel k A p) :
    Ideal.Quotient.mkₐ k (arcIdeal k A) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

/-- Universal arc generators are additive in `A`. -/
@[simp, grind =] theorem arcGen_add (i : ℕ) (a b : A) :
    arcGen k A i (a + b) = arcGen k A i a + arcGen k A i b := by
  have h := mk_eq_zero_of_rel (ArcRel.add (k := k) a b i); simp only [map_sub] at h
  change arcGen k A i (a + b) - arcGen k A i a - arcGen k A i b = 0 at h; linear_combination h

/-- Universal arc generators are `k`-homogeneous. -/
@[simp, grind =] theorem arcGen_smul (i : ℕ) (c : k) (a : A) :
    arcGen k A i (c • a) = c • arcGen k A i a := by
  have h := mk_eq_zero_of_rel (ArcRel.smul (k := k) c a i)
  simp only [map_sub, map_smul] at h; exact sub_eq_zero.mp h

/-- Universal arc generators vanish at `0`. -/
@[simp, grind =] theorem arcGen_zero (i : ℕ) : arcGen k A i (0 : A) = 0 := by
  simpa using arcGen_smul (k := k) (A := A) i (0 : k) (0 : A)

/-- The degree-`0` arc generator of `1` equals `1`. -/
@[simp, grind =] theorem arcGen_one_zero : arcGen k A 0 (1 : A) = 1 := by
  have h := mk_eq_zero_of_rel (ArcRel.one_zero (k := k) (A := A))
  simp only [map_sub, map_one] at h; exact sub_eq_zero.mp h

/-- Higher-degree arc generators of `1` vanish. -/
@[simp, grind =] theorem arcGen_one_succ (j : ℕ) : arcGen k A (j + 1) (1 : A) = 0 :=
  mk_eq_zero_of_rel (ArcRel.one_succ j)

/-- Higher-order Leibniz product rule for universal arc generators `arcGen`. -/
@[grind =] theorem arcGen_mul (i : ℕ) (a b : A) :
    arcGen k A i (a * b) = ∑ pq ∈ Finset.antidiagonal i, arcGen k A pq.1 a * arcGen k A pq.2 b := by
  have h := mk_eq_zero_of_rel (ArcRel.mul (k := k) a b i)
  simp only [map_sub, map_sum, map_mul] at h; exact sub_eq_zero.mp h

variable (k A) in
/-- Universal infinite Hasse–Schmidt derivation `A → HS^∞_{A/k}`. -/
def universalDeriv : InfiniteHasseSchmidtDeriv k A (ArcAlgebra k A) where
  toFun i := { toFun := arcGen k A i, map_add' := arcGen_add i, map_smul' := arcGen_smul i }
  map_one_zero' := arcGen_one_zero
  map_one_succ' := arcGen_one_succ
  map_mul' := arcGen_mul

/-- Componentwise evaluation of `universalDeriv` yields `arcGen`. -/
@[simp, grind =] theorem universalDeriv_apply (i : ℕ) (a : A) :
    universalDeriv k A i a = arcGen k A i a := rfl

variable (k A) in
/-- Degree-zero `k`-algebra homomorphism `A →ₐ[k] HS^∞_{A/k}` sending `a ↦ a^{(0)}`. -/
def ofBaseAlgHom : A →ₐ[k] ArcAlgebra k A := (universalDeriv k A).zeroAlgHom

/-- Evaluation of `ofBaseAlgHom` sends `a` to `arcGen k A 0 a`. -/
@[simp, grind =] theorem ofBaseAlgHom_apply (a : A) : ofBaseAlgHom k A a = arcGen k A 0 a := rfl

variable (k A) in
/-- Canonical `A`-algebra structure on `HS^∞_{A/k}` via `a ↦ a^{(0)}`. -/
instance (priority := 900) instAlgebraSelf : Algebra A (ArcAlgebra k A) :=
  (ofBaseAlgHom k A).toRingHom.toAlgebra

/-- The structure map `algebraMap A (HS^∞_{A/k})` sends `a` to `arcGen k A 0 a`. -/
theorem algebraMap_self_apply (a : A) : algebraMap A (ArcAlgebra k A) a = arcGen k A 0 a := rfl

variable (k A) in
/-- Scalar tower compatibility `k → A → HS^∞_{A/k}`. -/
instance instIsScalarTower : IsScalarTower k A (ArcAlgebra k A) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ ((ofBaseAlgHom k A).commutes c).symm

/-- Two `k`-algebra maps out of `HS^∞_{A/k}` are equal iff they agree on all `arcGen` elements. -/
@[ext] theorem algHom_ext {f g : ArcAlgebra k A →ₐ[k] R}
    (h : ∀ (i : ℕ) (a : A), f (arcGen k A i a) = g (arcGen k A i a)) : f = g :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun ai ↦ h ai.2 ai.1)

/-- Universal lift of an infinite Hasse–Schmidt derivation to `HS^∞_{A/k} →ₐ[k] R`. -/
def lift (D : InfiniteHasseSchmidtDeriv k A R) : ArcAlgebra k A →ₐ[k] R :=
  Ideal.Quotient.liftₐ (arcIdeal k A) (MvPolynomial.aeval fun ai : A × ℕ ↦ D ai.2 ai.1) <| by
    change arcIdeal k A ≤ RingHom.ker (MvPolynomial.aeval fun ai : A × ℕ ↦ D ai.2 ai.1).toRingHom
    rw [arcIdeal, Ideal.span_le]
    rintro p (⟨a, b, i⟩ | ⟨c, a, i⟩ | ⟨a, b, i⟩ | ⟨⟩ | ⟨j⟩) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, map_sum, map_mul, map_smul, map_one, MvPolynomial.aeval_X]
    · rw [map_add]; ring
    · exact sub_self _
    · rw [D.apply_mul, sub_self]
    · rw [D.apply_one_zero, sub_self]
    · exact D.apply_one_succ j

/-- Evaluating `lift D` on a universal arc generator `arcGen k A i a` recovers `D i a`. -/
@[simp, grind =] theorem lift_arcGen (D : InfiniteHasseSchmidtDeriv k A R) (i : ℕ) (a : A) :
    lift D (arcGen k A i a) = D i a := MvPolynomial.aeval_X _ (a, i)

/-- Evaluating `lift D` on `algebraMap A (HS^∞_{A/k}) a` recovers `D 0 a`. -/
@[simp] theorem lift_algebraMap_self (D : InfiniteHasseSchmidtDeriv k A R) (a : A) :
    lift D (algebraMap A (ArcAlgebra k A) a) = D 0 a := lift_arcGen D 0 a

/-- Functoriality of `HS^∞_{A/k}` along a `k`-algebra homomorphism `A →ₐ[k] B`. -/
def map (f : A →ₐ[k] B) : ArcAlgebra k A →ₐ[k] ArcAlgebra k B :=
  lift ((universalDeriv k B).precompAlgHom f)

/-- Action of `map f` on universal arc generators `arcGen`. -/
@[simp, grind =] theorem map_arcGen (f : A →ₐ[k] B) (i : ℕ) (a : A) :
    map f (arcGen k A i a) = arcGen k B i (f a) := lift_arcGen _ i a

/-- `map f` intertwines the canonical base inclusions `algebraMap A _` and `algebraMap B _`. -/
@[simp] theorem map_algebraMap_self (f : A →ₐ[k] B) (a : A) :
    map f (algebraMap A (ArcAlgebra k A) a) = algebraMap B (ArcAlgebra k B) (f a) :=
  map_arcGen f 0 a

/-- `map` preserves the identity `k`-algebra homomorphism. -/
@[simp] theorem map_id : map (AlgHom.id k A) = AlgHom.id k (ArcAlgebra k A) := by ext i a; simp

/-- `map` preserves composition of `k`-algebra homomorphisms. -/
@[simp] theorem map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    map (g.comp f) = (map g).comp (map f) := by ext i a; simp

variable (k A R) in
/-- Canonical bijection `Hom_{Alg_k}(HS^∞_{A/k}, R) ≃ HS^∞_k(A, R)`. -/
def algHomEquivDeriv : (ArcAlgebra k A →ₐ[k] R) ≃ InfiniteHasseSchmidtDeriv k A R where
  toFun φ := (universalDeriv k A).compAlgHom φ
  invFun := lift
  left_inv φ := algHom_ext fun i a ↦ lift_arcGen ((universalDeriv k A).compAlgHom φ) i a
  right_inv D := InfiniteHasseSchmidtDeriv.ext_apply fun i a ↦ lift_arcGen D i a

/-- Componentwise evaluation of `algHomEquivDeriv`. -/
@[simp, grind =] theorem algHomEquivDeriv_apply (φ : ArcAlgebra k A →ₐ[k] R) (i : ℕ) (a : A) :
    algHomEquivDeriv k A R φ i a = φ (arcGen k A i a) := rfl

/-- Inverse of `algHomEquivDeriv` is the universal `lift`. -/
@[simp, grind =] theorem algHomEquivDeriv_symm_apply (D : InfiniteHasseSchmidtDeriv k A R) :
    (algHomEquivDeriv k A R).symm D = lift D := rfl

variable (k A R) in
/-- Canonical bijection `HS^∞_k(A, R) ≃ Hom_{Alg_k}(A, R⟦X⟧)`. -/
def derivEquivAlgHomPowerSeries : InfiniteHasseSchmidtDeriv k A R ≃ (A →ₐ[k] PowerSeries R) where
  toFun := InfiniteHasseSchmidtDeriv.toPowerSeriesAlgHom
  invFun := InfiniteHasseSchmidtDeriv.ofPowerSeriesAlgHom
  left_inv D := InfiniteHasseSchmidtDeriv.ext_apply fun i a ↦ D.coeff_toPowerSeriesAlgHom i a
  right_inv ψ := AlgHom.ext fun a ↦ PowerSeries.ext fun i ↦
    (InfiniteHasseSchmidtDeriv.ofPowerSeriesAlgHom ψ).coeff_toPowerSeriesAlgHom i a

/-- Forward direction of `derivEquivAlgHomPowerSeries` is `toPowerSeriesAlgHom`. -/
@[simp, grind =] theorem derivEquivAlgHomPowerSeries_apply (D : InfiniteHasseSchmidtDeriv k A R) :
    derivEquivAlgHomPowerSeries k A R D = D.toPowerSeriesAlgHom := rfl

/-- Inverse direction of `derivEquivAlgHomPowerSeries` is `ofPowerSeriesAlgHom`. -/
@[simp, grind =] theorem derivEquivAlgHomPowerSeries_symm_apply (ψ : A →ₐ[k] PowerSeries R) :
    (derivEquivAlgHomPowerSeries k A R).symm ψ =
      InfiniteHasseSchmidtDeriv.ofPowerSeriesAlgHom ψ := rfl

variable (k A R) in
/-- Combined universal bijection `Hom_{Alg_k}(HS^∞_{A/k}, R) ≃ Hom_{Alg_k}(A, R⟦X⟧)`. -/
def algHomEquivPowerSeries : (ArcAlgebra k A →ₐ[k] R) ≃ (A →ₐ[k] PowerSeries R) :=
  (algHomEquivDeriv k A R).trans (derivEquivAlgHomPowerSeries k A R)

/-- The `i`-th power series coefficient of `algHomEquivPowerSeries φ a` equals `φ (arcGen i a)`. -/
@[simp] theorem coeff_algHomEquivPowerSeries (φ : ArcAlgebra k A →ₐ[k] R) (i : ℕ) (a : A) :
    PowerSeries.coeff i (algHomEquivPowerSeries k A R φ a) = φ (arcGen k A i a) :=
  InfiniteHasseSchmidtDeriv.coeff_toPowerSeriesAlgHom _ i a

/-- Inverse of `algHomEquivPowerSeries` evaluates on `arcGen` via `PowerSeries.coeff`. -/
@[simp] theorem algHomEquivPowerSeries_symm_arcGen (ψ : A →ₐ[k] PowerSeries R) (i : ℕ) (a : A) :
    (algHomEquivPowerSeries k A R).symm ψ (arcGen k A i a) = PowerSeries.coeff i (ψ a) :=
  lift_arcGen _ i a

/-- Naturality of `algHomEquivPowerSeries` under precomposition with `map f`. -/
@[simp] theorem algHomEquivPowerSeries_comp_map (f : A →ₐ[k] B) (φ : ArcAlgebra k B →ₐ[k] R) :
    algHomEquivPowerSeries k A R (φ.comp (map f)) = (algHomEquivPowerSeries k B R φ).comp f := by
  ext a i; simp

/-- Naturality of `algHomEquivPowerSeries` under postcomposition with `g : R →ₐ[k] S`. -/
theorem algHomEquivPowerSeries_postcomp (g : R →ₐ[k] S) (φ : ArcAlgebra k A →ₐ[k] R) :
    algHomEquivPowerSeries k A S (g.comp φ) =
      (PowerSeries.mapAlgHom g).comp (algHomEquivPowerSeries k A R φ) := by ext a i; rfl

/-- Localization isomorphism `(HS^∞_{A/k})_{s^{(0)}} ≃ₐ[k] HS^∞_{B/k}` away from `s`. -/
def localizationAwayEquiv (s : A) [Algebra A B] [IsScalarTower k A B] [IsLocalization.Away s B] :
    Localization.Away (algebraMap A (ArcAlgebra k A) s) ≃ₐ[k] ArcAlgebra k B := by
  set s₀ : ArcAlgebra k A := algebraMap A (ArcAlgebra k A) s
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let φ₀ : ArcAlgebra k A →ₐ[k] ArcAlgebra k B := map f
  have hs₀ : IsUnit (φ₀ s₀) := by
    rw [show φ₀ s₀ = algebraMap B (ArcAlgebra k B) (algebraMap A B s) from map_algebraMap_self f s]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) s).map (algebraMap B _)
  let L := Localization.Away s₀
  let ιL : ArcAlgebra k A →ₐ[k] L := IsScalarTower.toAlgHom k (ArcAlgebra k A) L
  let g₁ : L →ₐ[k] ArcAlgebra k B := liftAwayAlgHom s₀ φ₀ hs₀
  let ψA : A →ₐ[k] PowerSeries L := algHomEquivPowerSeries k A L ιL
  have hψA : IsUnit (ψA s) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    change IsUnit (PowerSeries.coeff 0 (algHomEquivPowerSeries k A L ιL s))
    rw [coeff_algHomEquivPowerSeries]; exact IsLocalization.Away.algebraMap_isUnit (S := L) s₀
  let ψB : B →ₐ[k] PowerSeries L := liftAwayAlgHom s ψA hψA
  let g₂ : ArcAlgebra k B →ₐ[k] L := (algHomEquivPowerSeries k B L).symm ψB
  have hg₂φ₀ : g₂.comp φ₀ = ιL := by
    apply (algHomEquivPowerSeries k A L).injective
    rw [algHomEquivPowerSeries_comp_map, show algHomEquivPowerSeries k B L g₂ = ψB from
      (algHomEquivPowerSeries k B L).apply_symm_apply ψB]
    exact liftAwayAlgHom_comp s ψA hψA
  refine AlgEquiv.ofAlgHom g₁ g₂ ?_ ?_
  · apply (algHomEquivPowerSeries k B (ArcAlgebra k B)).injective
    have hEq : (algHomEquivPowerSeries k B _ (g₁.comp g₂)).comp f =
        (algHomEquivPowerSeries k B _ (AlgHom.id k _)).comp f := by
      rw [← algHomEquivPowerSeries_comp_map, ← algHomEquivPowerSeries_comp_map,
        AlgHom.comp_assoc, hg₂φ₀, liftAwayAlgHom_comp s₀ φ₀ hs₀, AlgHom.id_comp]
    exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers s)
      (RingHom.ext fun r ↦ DFunLike.congr_fun hEq r))
  · have hEq : (g₂.comp g₁).comp ιL = (AlgHom.id k L).comp ιL := by
      rw [AlgHom.comp_assoc, liftAwayAlgHom_comp s₀ φ₀ hs₀, hg₂φ₀, AlgHom.id_comp]
    exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers s₀)
      (RingHom.ext fun r ↦ DFunLike.congr_fun hEq r))

/-- Action of `localizationAwayEquiv` on elements from `HS^∞_{A/k}` agrees with `map`. -/
@[simp] theorem localizationAwayEquiv_algebraMap (s : A) [Algebra A B] [IsScalarTower k A B]
    [IsLocalization.Away s B] (x : ArcAlgebra k A) : localizationAwayEquiv (k := k) (B := B) s
        (algebraMap (ArcAlgebra k A) (Localization.Away (algebraMap A (ArcAlgebra k A) s)) x) =
      map (IsScalarTower.toAlgHom k A B) x := by
  have hs₀ : IsUnit (map (IsScalarTower.toAlgHom k A B) (algebraMap A (ArcAlgebra k A) s)) :=
    map_algebraMap_self (IsScalarTower.toAlgHom k A B) s ▸
      (IsLocalization.Away.algebraMap_isUnit (S := B) s).map (algebraMap B _)
  exact liftAwayAlgHom_algebraMap _ _ hs₀ x

/-- If `B` is localized away from `s`, `HS^∞_{B/k}` is localized away from `s^{(0)}`. -/
theorem isLocalization_away (s : A) [Algebra A B] [IsScalarTower k A B] [IsLocalization.Away s B] :
    let : Algebra (ArcAlgebra k A) (ArcAlgebra k B) :=
      (map (IsScalarTower.toAlgHom k A B)).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap A (ArcAlgebra k A) s) (ArcAlgebra k B) := by
  let : Algebra (ArcAlgebra k A) (ArcAlgebra k B) :=
    (map (IsScalarTower.toAlgHom k A B)).toRingHom.toAlgebra
  set s₀ := algebraMap A (ArcAlgebra k A) s
  let e : Localization.Away s₀ ≃ₐ[ArcAlgebra k A] ArcAlgebra k B :=
    AlgEquiv.ofCommutes (localizationAwayEquiv (k := k) (B := B) s).toRingEquiv
      fun x ↦ localizationAwayEquiv_algebraMap (B := B) s x
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers s₀) e

variable (k) in
/-- Canonical `k`-algebra isomorphism `HS^∞_{(k[x_j])/k} ≃ₐ[k] k[y_{j, i} : j ∈ σ, i ∈ ℕ]`. -/
def mvPolynomialEquiv (σ : Type*) :
    ArcAlgebra k (MvPolynomial σ k) ≃ₐ[k] MvPolynomial (σ × ℕ) k := by
  let ψ : MvPolynomial σ k →ₐ[k] PowerSeries (MvPolynomial (σ × ℕ) k) :=
    MvPolynomial.aeval fun j : σ ↦ PowerSeries.mk fun i : ℕ ↦ MvPolynomial.X (j, i)
  let f : ArcAlgebra k (MvPolynomial σ k) →ₐ[k] MvPolynomial (σ × ℕ) k :=
    (algHomEquivPowerSeries k (MvPolynomial σ k) (MvPolynomial (σ × ℕ) k)).symm ψ
  let g : MvPolynomial (σ × ℕ) k →ₐ[k] ArcAlgebra k (MvPolynomial σ k) :=
    MvPolynomial.aeval fun ji : σ × ℕ ↦ arcGen k (MvPolynomial σ k) ji.2 (MvPolynomial.X ji.1)
  refine AlgEquiv.ofAlgHom f g (MvPolynomial.algHom_ext fun ⟨j, i⟩ ↦ by simp [f, g, ψ]) ?_
  apply (algHomEquivPowerSeries k (MvPolynomial σ k) _).injective
  refine MvPolynomial.algHom_ext fun j ↦ PowerSeries.ext fun i ↦ ?_
  rw [algHomEquivPowerSeries_postcomp, AlgHom.comp_apply]
  have hf : algHomEquivPowerSeries k (MvPolynomial σ k) _ f = ψ :=
    (algHomEquivPowerSeries k (MvPolynomial σ k) _).apply_symm_apply ψ
  rw [hf]; change g (PowerSeries.coeff i (ψ (MvPolynomial.X j))) = _; simp [ψ, g]

/-- `mvPolynomialEquiv` maps `arcGen i (X j)` to `X (j, i)`. -/
@[simp, grind =] theorem mvPolynomialEquiv_arcGen_X (σ : Type*) (i : ℕ) (j : σ) :
    mvPolynomialEquiv k σ (arcGen k (MvPolynomial σ k) i (MvPolynomial.X j)) =
      MvPolynomial.X (j, i) := by simp [mvPolynomialEquiv]

/-- Inverse of `mvPolynomialEquiv` maps `X (j, i)` to `arcGen i (X j)`. -/
@[simp, grind =] theorem mvPolynomialEquiv_symm_X (σ : Type*) (ji : σ × ℕ) :
    (mvPolynomialEquiv k σ).symm (MvPolynomial.X ji) =
      arcGen k (MvPolynomial σ k) ji.2 (MvPolynomial.X ji.1) := by simp [mvPolynomialEquiv]

/-- Over a domain `k`, `HS^∞_{k[x_j]/k}` is an integral domain. -/
instance instIsDomainMvPolynomial [IsDomain k] (σ : Type*) :
    IsDomain (ArcAlgebra k (MvPolynomial σ k)) :=
  Function.Injective.isDomain (mvPolynomialEquiv k σ).toRingHom (mvPolynomialEquiv k σ).injective

/-- Over `ℚ`, the space of infinite Hasse–Schmidt derivations on `ℚ[x]` is nontrivial. -/
scoped instance instNontrivialDerivRatPoly :
    Nontrivial (InfiniteHasseSchmidtDeriv ℚ (MvPolynomial Unit ℚ) ℚ) := by
  let ψ₁ : MvPolynomial Unit ℚ →ₐ[ℚ] PowerSeries ℚ := MvPolynomial.aeval fun _ ↦ PowerSeries.X
  let ψ₂ : MvPolynomial Unit ℚ →ₐ[ℚ] PowerSeries ℚ := MvPolynomial.aeval fun _ ↦ 0
  refine ⟨(derivEquivAlgHomPowerSeries ℚ (MvPolynomial Unit ℚ) ℚ).symm ψ₁,
    (derivEquivAlgHomPowerSeries ℚ (MvPolynomial Unit ℚ) ℚ).symm ψ₂, fun h ↦ ?_⟩
  have h1 := congrArg (fun D ↦ D 1 (MvPolynomial.X ())) h
  simp [ψ₁, ψ₂] at h1

/-- Positive and negative witnesses for `ArcAlgebra` and infinite Hasse–Schmidt derivations. -/
theorem nontrivial_arcAlgebra_and_not_deriv_witness :
    Nontrivial (ArcAlgebra ℚ (MvPolynomial Unit ℚ)) ∧
      (∃ D : InfiniteHasseSchmidtDeriv ℚ (MvPolynomial Unit ℚ) ℚ,
        D 1 (MvPolynomial.X ()) = 1) ∧
      (∃ g : ℕ → MvPolynomial Unit ℚ →ₗ[ℚ] ℚ, ¬ g 0 1 = 1) := by
  refine ⟨inferInstance, ?_, ⟨fun _ ↦ 0, by simp⟩⟩
  refine ⟨(derivEquivAlgHomPowerSeries ℚ (MvPolynomial Unit ℚ) ℚ).symm
    (MvPolynomial.aeval fun _ ↦ PowerSeries.X), ?_⟩
  simp

end ArcAlgebra

namespace HasseSchmidtAlgebra

variable {k : Type*} [CommRing k] {m m' : ℕ} {A B R : Type*}
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

/-- Canonical `k`-algebra homomorphism `ι_m : HS^m_{A/k} →ₐ[k] HS^∞_{A/k}`. -/
def toArcAlgebra (m : ℕ) : HasseSchmidtAlgebra k m A →ₐ[k] ArcAlgebra k A :=
  lift ((ArcAlgebra.universalDeriv k A).toOrder m)

/-- `toArcAlgebra m` maps universal jet generators `jetGen` to arc generators `arcGen`. -/
@[simp, grind =] theorem toArcAlgebra_jetGen (m : ℕ) (i : Fin (m + 1)) (a : A) :
    toArcAlgebra m (jetGen k m A i a) = ArcAlgebra.arcGen k A i a := lift_jetGen _ i a

/-- `toArcAlgebra m` preserves the base inclusion `algebraMap A _`. -/
@[simp] theorem toArcAlgebra_algebraMap_self (m : ℕ) (a : A) :
    toArcAlgebra m (algebraMap A (HasseSchmidtAlgebra k m A) a) =
      algebraMap A (ArcAlgebra k A) a := toArcAlgebra_jetGen m 0 a

/-- Compatibility of `toArcAlgebra` with transition maps `iotaLE h`. -/
@[simp] theorem toArcAlgebra_comp_iotaLE (h : m ≤ m') :
    (toArcAlgebra (k := k) (A := A) m').comp (iotaLE h) = toArcAlgebra m := by ext i a; simp

/-- Naturality square relating `ArcAlgebra.map f` and `toArcAlgebra m`. -/
theorem arcMap_comp_toArcAlgebra (m : ℕ) (f : A →ₐ[k] B) :
    (ArcAlgebra.map f).comp (toArcAlgebra m) = (toArcAlgebra m).comp (map m f) := by ext i a; simp

variable (k m A R) in
/-- Truncation map `Θ_m : Hom_{Alg_k}(A, R[t]/(t^(m+1))) → Hom_{Alg_k}(A, R[t]/(t^m))`. -/
def truncComp (ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m) :=
  ((AdjoinRoot.truncStep (R := R) m).restrictScalars k).comp ψ

/-- Evaluation of `truncComp` applies single-step truncation `truncStep m`. -/
@[simp, grind =] theorem truncComp_apply (ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1))) (a : A) :
    truncComp k m A R ψ a = AdjoinRoot.truncStep m (ψ a) := rfl

/-- If `A` is formally smooth over `k` and `m ≥ 1`, then `Θ_m` is surjective. -/
theorem truncComp_surjective [Algebra.FormallySmooth k A] {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (truncComp k m A R) := fun ψ₀ ↦
  let τ := (AdjoinRoot.truncStep (R := R) m).restrictScalars k
  have hnil : IsNilpotent (RingHom.ker τ.toRingHom) := ⟨2, AdjoinRoot.ker_truncStep_sq_eq_bot hm⟩
  ⟨Algebra.FormallySmooth.liftOfSurjective ψ₀ τ (AdjoinRoot.truncStep_surjective m) hnil,
    Algebra.FormallySmooth.comp_liftOfSurjective ψ₀ τ (AdjoinRoot.truncStep_surjective m) hnil⟩

/-- If `A` is formally étale over `k` and `m ≥ 1`, then `Θ_m` is bijective. -/
theorem truncComp_bijective [Algebra.FormallyEtale k A] {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (truncComp k m A R) := by
  refine ⟨?_, truncComp_surjective hm⟩
  let τ : AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[k] AdjoinRoot ((X : R[X]) ^ m) :=
    (AdjoinRoot.truncStep (R := R) m).restrictScalars k
  let I : Ideal (AdjoinRoot ((X : R[X]) ^ (m + 1))) := RingHom.ker τ.toRingHom
  intro ψ₁ ψ₂ hψ
  refine Algebra.FormallyUnramified.comp_injective I (AdjoinRoot.ker_truncStep_sq_eq_bot hm) ?_
  ext a; change Ideal.Quotient.mk I (ψ₁ a) = Ideal.Quotient.mk I (ψ₂ a)
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]; exact DFunLike.congr_fun hψ a

private theorem truncCoeff_zero_of_lift {m : ℕ} (hm : 1 ≤ m)
    {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)}
    (ψ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀}) (a : A) :
    AdjoinRoot.truncCoeff (m + 1) 0 (ψ.val a) = AdjoinRoot.truncCoeff m 0 (ψ₀ a) := by
  rw [← AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.le_succ m) (by omega),
    ← AdjoinRoot.truncStep_def, ← truncComp_apply, ψ.property]

/-- Perturbation `ψ + D(-) · t̄^m` of a lift `ψ ∈ Θ_m⁻¹(ψ₀)` by `D : Der_k(A, R)`. -/
def addDerivationToLift {m : ℕ} (hm : 1 ≤ m) {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r) (D : Derivation k A R)
    (ψ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀}) :
    {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀} := by
  refine ⟨{
    toFun a := ψ.val a + algebraMap R _ (D a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m
    map_one' := by simp
    map_mul' a b := by
      have hsq : AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m *
          AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m = 0 := by
        rw [← pow_add]; exact AdjoinRoot.root_pow_eq_zero_of_le (by omega)
      have hdd : (algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D a) *
            AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m) *
          (algebraMap R _ (D b) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m) = 0 := by
        rw [mul_mul_mul_comm, hsq, mul_zero]
      have ha : ψ.val a * (algebraMap R _ (D b) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m) =
          algebraMap R _ (a • D b) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m := by
        rw [AdjoinRoot.mul_algebraMap_mul_root_pow_self, truncCoeff_zero_of_lift hm ψ, hsmul]
      have hb : (algebraMap R _ (D a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m) * ψ.val b =
          algebraMap R _ (b • D a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m := by
        rw [mul_comm _ (ψ.val b), AdjoinRoot.mul_algebraMap_mul_root_pow_self,
          truncCoeff_zero_of_lift hm ψ, hsmul]
      rw [map_mul, Derivation.leibniz, map_add, add_mul, mul_add, add_mul, add_mul, ha, hb, hdd]
      ring
    map_zero' := by simp
    map_add' a b := by rw [map_add, map_add, map_add, add_mul]; ring
    commutes' c := by simp }, AlgHom.ext fun a ↦ ?_⟩
  simp only [truncComp_apply, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_add, map_mul, AdjoinRoot.truncStep_root_pow_self, mul_zero, add_zero]
  exact DFunLike.congr_fun ψ.property a

/-- Evaluation formula for the perturbed lift `addDerivationToLift`. -/
@[simp, grind =] theorem addDerivationToLift_coe_apply {m : ℕ} (hm : 1 ≤ m)
    {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r) (D : Derivation k A R)
    (ψ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀}) (a : A) :
    (addDerivationToLift hm hsmul D ψ).val a =
      ψ.val a + algebraMap R _ (D a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m := rfl

private theorem sub_lift_eq_mul_root_pow {m : ℕ} {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)}
    (ψ₂ ψ₁ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀})
    (x : A) :
    ψ₂.val x - ψ₁.val x =
      algebraMap R _ (AdjoinRoot.truncCoeff (m + 1) m (ψ₂.val x - ψ₁.val x)) *
        AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m := by
  have hx : ψ₂.val x - ψ₁.val x ∈ RingHom.ker (AdjoinRoot.truncStep (R := R) m).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
      ← truncComp_apply, ← truncComp_apply, ψ₂.property, ψ₁.property, sub_self]
  have heq := congrArg Subtype.val
    ((AdjoinRoot.kerTruncStepEquiv (R := R) m).apply_symm_apply ⟨ψ₂.val x - ψ₁.val x, hx⟩)
  rw [AdjoinRoot.kerTruncStepEquiv_symm_apply, AdjoinRoot.kerTruncStepEquiv_apply_coe] at heq
  exact heq.symm

/-- Difference `k`-derivation `a ↦ truncCoeff (m + 1) m (ψ₂ a - ψ₁ a)` between two lifts. -/
def subLiftDerivation (m : ℕ) {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r)
    (ψ₂ ψ₁ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀})
    (hm : 1 ≤ m) : Derivation k A R where
  toLinearMap := ((AdjoinRoot.truncCoeff (R := R) (m + 1) m).restrictScalars k).comp
      (ψ₂.val.toLinearMap - ψ₁.val.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    have hker := fun x : A ↦ sub_lift_eq_mul_root_pow ψ₂ ψ₁ x
    have hmul : ψ₂.val (a * b) - ψ₁.val (a * b) =
        algebraMap R _ (a • AdjoinRoot.truncCoeff (m + 1) m (ψ₂.val b - ψ₁.val b) +
          b • AdjoinRoot.truncCoeff (m + 1) m (ψ₂.val a - ψ₁.val a)) *
          AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m := by
      calc ψ₂.val (a * b) - ψ₁.val (a * b)
          = ψ₂.val a * (ψ₂.val b - ψ₁.val b) + (ψ₂.val a - ψ₁.val a) * ψ₁.val b := by
              rw [map_mul, map_mul]; ring
        _ = ψ₂.val a * (algebraMap R _ (AdjoinRoot.truncCoeff (m + 1) m (ψ₂.val b - ψ₁.val b)) *
              AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m) +
            (algebraMap R _ (AdjoinRoot.truncCoeff (m + 1) m (ψ₂.val a - ψ₁.val a)) *
              AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m) * ψ₁.val b := by rw [← hker b, ← hker a]
        _ = _ := by
              rw [AdjoinRoot.mul_algebraMap_mul_root_pow_self, mul_comm _ (ψ₁.val b),
                AdjoinRoot.mul_algebraMap_mul_root_pow_self, truncCoeff_zero_of_lift hm ψ₂ a,
                truncCoeff_zero_of_lift hm ψ₁ b, ← hsmul, ← hsmul, map_add, add_mul]
    have happ := congrArg (AdjoinRoot.truncCoeff (m + 1) m) hmul
    rwa [AdjoinRoot.truncCoeff_algebraMap_mul_root_pow (Nat.lt_succ_self m)] at happ

/-- Evaluation formula for the difference derivation `subLiftDerivation`. -/
@[simp, grind =] theorem subLiftDerivation_apply {m : ℕ}
    {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r)
    (ψ₂ ψ₁ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀})
    (hm : 1 ≤ m) (a : A) :
    subLiftDerivation m hsmul ψ₂ ψ₁ hm a =
      AdjoinRoot.truncCoeff (m + 1) m (ψ₂.val a - ψ₁.val a) := rfl

/-- Explicit torsor bijection `Der_k(A, R) ≃ Θ_m⁻¹(ψ₀)` around any base lift `ψ`. -/
def derivationEquivTruncFiber {m : ℕ} (hm : 1 ≤ m)
    {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r)
    (ψ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀}) :
    Derivation k A R ≃
      {ψ' : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ' = ψ₀} where
  toFun D := addDerivationToLift hm hsmul D ψ
  invFun ψ' := subLiftDerivation m hsmul ψ' ψ hm
  left_inv D := by ext a; simp
  right_inv ψ' := by
    ext a; rw [addDerivationToLift_coe_apply, subLiftDerivation_apply,
      ← sub_lift_eq_mul_root_pow ψ' ψ a, add_sub_cancel]

/-- Forward evaluation formula for `derivationEquivTruncFiber`. -/
@[simp, grind =] theorem derivationEquivTruncFiber_apply_coe {m : ℕ} (hm : 1 ≤ m)
    {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r)
    (ψ : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀})
    (D : Derivation k A R) (a : A) : (derivationEquivTruncFiber hm hsmul ψ D).val a =
      ψ.val a + algebraMap R _ (D a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ m := rfl

/-- Inverse evaluation formula for `derivationEquivTruncFiber`. -/
@[simp, grind =] theorem derivationEquivTruncFiber_symm_apply {m : ℕ} (hm : 1 ≤ m)
    {ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)} [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r)
    (ψ ψ' : {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀}) (a : A) :
    ((derivationEquivTruncFiber hm hsmul ψ).symm ψ') a =
      AdjoinRoot.truncCoeff (m + 1) m (ψ'.val a - ψ.val a) := rfl

/-- `AddTorsor` structure under `Der_k(A, R)` on any nonempty fiber `Θ_m⁻¹(ψ₀)` for `m ≥ 1`. -/
@[instance_reducible]
def truncFiberAddTorsor {m : ℕ} (hm : 1 ≤ m) (ψ₀ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ m)) [Module A R]
    (hsmul : ∀ (a : A) (r : R), a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r)
    [Nonempty {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀}] :
    AddTorsor (Derivation k A R)
      {ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) // truncComp k m A R ψ = ψ₀} where
  vadd := addDerivationToLift hm hsmul
  zero_vadd ψ := Subtype.ext <| AlgHom.ext fun a ↦ by
    change (addDerivationToLift hm hsmul 0 ψ).val a = ψ.val a
    rw [addDerivationToLift_coe_apply, zero_apply, map_zero, zero_mul, add_zero]
  add_vadd D₁ D₂ ψ := Subtype.ext <| AlgHom.ext fun a ↦ by
    change (addDerivationToLift hm hsmul (D₁ + D₂) ψ).val a =
      (addDerivationToLift hm hsmul D₁ (addDerivationToLift hm hsmul D₂ ψ)).val a
    simp only [addDerivationToLift_coe_apply, FunLike.coe_add, Pi.add_apply, map_add, add_mul]; ring
  vsub ψ' ψ := subLiftDerivation m hsmul ψ' ψ hm
  vsub_vadd' ψ' ψ := (derivationEquivTruncFiber hm hsmul ψ).right_inv ψ'
  vadd_vsub' D ψ := (derivationEquivTruncFiber hm hsmul ψ).left_inv D

variable (k m) in
/-- Universal evaluation `k[x_j] →ₐ[k] k[y_{j, i}][t]/(t^(m+1))`. -/
def mvPolynomialTruncEval (σ : Type*) :
    MvPolynomial σ k →ₐ[k] AdjoinRoot ((X : (MvPolynomial (σ × Fin (m + 1)) k)[X]) ^ (m + 1)) :=
  MvPolynomial.aeval fun j : σ ↦
    ∑ i : Fin (m + 1), algebraMap (MvPolynomial (σ × Fin (m + 1)) k)
        (AdjoinRoot ((X : (MvPolynomial (σ × Fin (m + 1)) k)[X]) ^ (m + 1)))
        (MvPolynomial.X (j, i)) *
        AdjoinRoot.root ((X : (MvPolynomial (σ × Fin (m + 1)) k)[X]) ^ (m + 1)) ^ (i : ℕ)

/-- The `i`-th jet polynomial `F_i(y) ∈ k[y_{j, r}]` from `p(∑ y_{j, r} t̄^r) = ∑ F_i(y) t̄^i`. -/
def jetPoly (m : ℕ) {σ : Type*} (p : MvPolynomial σ k) (i : Fin (m + 1)) :
    MvPolynomial (σ × Fin (m + 1)) k :=
  AdjoinRoot.truncCoeff (m + 1) i (mvPolynomialTruncEval k m σ p)

/-- Definitional unfolding of `jetPoly m p i` via `AdjoinRoot.truncCoeff`. -/
theorem jetPoly_def {σ : Type*} (m : ℕ) (p : MvPolynomial σ k) (i : Fin (m + 1)) :
    jetPoly m p i = AdjoinRoot.truncCoeff (m + 1) i (mvPolynomialTruncEval k m σ p) := rfl

/-- Expansion identity `p(∑ y_{j,i} t̄^i) = ∑_{i=0}^m F_i(y) t̄^i` in `k[y][t]/(t^(m+1))`. -/
theorem mvPolynomialTruncEval_eq_sum_jetPoly {σ : Type*} (m : ℕ) (p : MvPolynomial σ k) :
    mvPolynomialTruncEval k m σ p = ∑ i : Fin (m + 1), algebraMap _ _ (jetPoly m p i) *
          AdjoinRoot.root ((X : (MvPolynomial (σ × Fin (m + 1)) k)[X]) ^ (m + 1)) ^ (i : ℕ) :=
  AdjoinRoot.eq_sum_truncCoeff m (mvPolynomialTruncEval k m σ p)

/-- The `i`-th jet polynomial of the coordinate variable `X j` is `X (j, i)`. -/
@[simp, grind =] theorem jetPoly_X {σ : Type*} (m : ℕ) (j : σ) (i : Fin (m + 1)) :
    jetPoly (k := k) m (MvPolynomial.X j) i = MvPolynomial.X (j, i) := by
  simp [jetPoly, mvPolynomialTruncEval]

/-- The degree-`0` jet polynomial substitutes each `X j` by `X (j, 0)`. -/
@[simp, grind =] theorem jetPoly_zero_eq_aeval {σ : Type*} (m : ℕ) (p : MvPolynomial σ k) :
    jetPoly m p 0 = MvPolynomial.aeval (fun j : σ ↦ MvPolynomial.X (j, 0)) p := by
  have hev : ((AdjoinRoot.truncEvalZero (m + 1)).restrictScalars k).comp
      (mvPolynomialTruncEval k m σ) = MvPolynomial.aeval (fun j : σ ↦ MvPolynomial.X (j, 0)) :=
    MvPolynomial.algHom_ext fun j ↦ by
      simpa [mvPolynomialTruncEval] using
        AdjoinRoot.truncCoeff_sum_of_mul_root_pow m (fun x ↦ MvPolynomial.X (j, x)) 0
  simpa [jetPoly] using DFunLike.congr_fun hev p

variable (k) in
/-- Canonical `k`-algebra isomorphism `HS^m_{(k[x_j])/k} ≃ₐ[k] k[y_{j, i} : j ∈ σ, 0 ≤ i ≤ m]`. -/
def mvPolynomialEquiv (m : ℕ) (σ : Type*) :
    HasseSchmidtAlgebra k m (MvPolynomial σ k) ≃ₐ[k] MvPolynomial (σ × Fin (m + 1)) k := by
  let f : HasseSchmidtAlgebra k m (MvPolynomial σ k) →ₐ[k] MvPolynomial (σ × Fin (m + 1)) k :=
    (algHomEquivTrunc k m (MvPolynomial σ k) (MvPolynomial (σ × Fin (m + 1)) k)).symm
      (mvPolynomialTruncEval k m σ)
  let g : MvPolynomial (σ × Fin (m + 1)) k →ₐ[k] HasseSchmidtAlgebra k m (MvPolynomial σ k) :=
    MvPolynomial.aeval fun ji : σ × Fin (m + 1) ↦
      jetGen k m (MvPolynomial σ k) ji.2 (MvPolynomial.X ji.1)
  refine AlgEquiv.ofAlgHom f g
    (MvPolynomial.algHom_ext fun ⟨j, i⟩ ↦ by simp [f, g, mvPolynomialTruncEval]) ?_
  apply (algHomEquivTrunc k m (MvPolynomial σ k) _).injective
  refine MvPolynomial.algHom_ext fun j ↦ AdjoinRoot.trunc_ext fun i hi ↦ ?_
  rw [algHomEquivTrunc_postcomp, AlgHom.comp_apply, AdjoinRoot.truncCoeff_truncMapAlgHom]
  have hf : algHomEquivTrunc k m (MvPolynomial σ k) _ f = mvPolynomialTruncEval k m σ :=
    (algHomEquivTrunc k m (MvPolynomial σ k) _).apply_symm_apply _
  rw [hf]; change g (jetPoly m (MvPolynomial.X j) ⟨i, hi⟩) =
    AdjoinRoot.truncCoeff (m + 1) (⟨i, hi⟩ : Fin (m + 1))
      (algHomEquivTrunc k m (MvPolynomial σ k) _ (AlgHom.id k _) (MvPolynomial.X j))
  rw [jetPoly_X, truncCoeff_algHomEquivTrunc]; simp [g]

/-- `mvPolynomialEquiv` maps `jetGen i p` to the jet polynomial `jetPoly m p i`. -/
@[simp, grind =] theorem mvPolynomialEquiv_jetGen (m : ℕ) (σ : Type*) (i : Fin (m + 1))
    (p : MvPolynomial σ k) :
    mvPolynomialEquiv k m σ (jetGen k m (MvPolynomial σ k) i p) = jetPoly m p i := by
  simp [mvPolynomialEquiv, jetPoly]

/-- Inverse of `mvPolynomialEquiv` maps `X (j, i)` to `jetGen i (X j)`. -/
@[simp, grind =] theorem mvPolynomialEquiv_symm_X (m : ℕ) (σ : Type*) (ji : σ × Fin (m + 1)) :
    (mvPolynomialEquiv k m σ).symm (MvPolynomial.X ji) =
      jetGen k m (MvPolynomial σ k) ji.2 (MvPolynomial.X ji.1) := by simp [mvPolynomialEquiv]

/-- Over a domain `k`, `HS^m_{k[x_j]/k}` is an integral domain. -/
instance instIsDomainMvPolynomial [IsDomain k] (m : ℕ) (σ : Type*) :
    IsDomain (HasseSchmidtAlgebra k m (MvPolynomial σ k)) :=
  Function.Injective.isDomain (mvPolynomialEquiv k m σ).toRingHom
    (mvPolynomialEquiv k m σ).injective

/-- Quotient presentation `HS^m_{B/k} ⧸ (f_ℓ^{(i)}) ≃ₐ[k] HS^m_{(B ⧸ (f_ℓ))/k}`. -/
def quotientSpanRangeEquiv {Λ : Type*} (m : ℕ) (f : Λ → B) : (HasseSchmidtAlgebra k m B ⧸
      Ideal.span (Set.range fun li : Λ × Fin (m + 1) ↦ jetGen k m B li.2 (f li.1))) ≃ₐ[k]
      HasseSchmidtAlgebra k m (B ⧸ Ideal.span (Set.range f)) := by
  set I : Ideal B := Ideal.span (Set.range f)
  set J : Ideal (HasseSchmidtAlgebra k m B) :=
    Ideal.span (Set.range fun li : Λ × Fin (m + 1) ↦ jetGen k m B li.2 (f li.1))
  let q : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
  let Φ : HasseSchmidtAlgebra k m B ⧸ J →ₐ[k] HasseSchmidtAlgebra k m (B ⧸ I) :=
    Ideal.Quotient.liftₐ J (map m q) <| by
      change J ≤ RingHom.ker (map m q).toRingHom; rw [Ideal.span_le]
      rintro _ ⟨⟨l, i⟩, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_jetGen]
      rw [show q (f l) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l, rfl⟩),
        jetGen_zero]
  let mkJ : HasseSchmidtAlgebra k m B →ₐ[k] HasseSchmidtAlgebra k m B ⧸ J := Ideal.Quotient.mkₐ k J
  let ψB : B →ₐ[k] AdjoinRoot ((X : (HasseSchmidtAlgebra k m B ⧸ J)[X]) ^ (m + 1)) :=
    algHomEquivTrunc k m B _ mkJ
  let ψBI : B ⧸ I →ₐ[k] AdjoinRoot ((X : (HasseSchmidtAlgebra k m B ⧸ J)[X]) ^ (m + 1)) :=
    Ideal.Quotient.liftₐ I ψB <| by
      change I ≤ RingHom.ker ψB.toRingHom; rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      refine AdjoinRoot.trunc_ext fun i hi ↦ ?_; rw [map_zero]
      change AdjoinRoot.truncCoeff (m + 1) (⟨i, hi⟩ : Fin (m + 1))
        (algHomEquivTrunc k m B _ mkJ (f l)) = 0
      rw [truncCoeff_algHomEquivTrunc]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(l, ⟨i, hi⟩), rfl⟩)
  let Ψ : HasseSchmidtAlgebra k m (B ⧸ I) →ₐ[k] HasseSchmidtAlgebra k m B ⧸ J :=
    (algHomEquivTrunc k m (B ⧸ I) _).symm ψBI
  have hΨq : (algHomEquivTrunc k m (B ⧸ I) _ Ψ).comp q = ψB := by
    rw [show algHomEquivTrunc k m (B ⧸ I) _ Ψ = ψBI from
      (algHomEquivTrunc k m (B ⧸ I) _).apply_symm_apply ψBI]; rfl
  refine AlgEquiv.ofAlgHom Φ Ψ ?_ ?_
  · apply (algHomEquivTrunc k m (B ⧸ I) _).injective
    refine Ideal.Quotient.algHom_ext k ?_; ext b; refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, algHomEquivTrunc_postcomp, AlgHom.comp_apply,
      AdjoinRoot.truncCoeff_truncMapAlgHom]
    have hb : algHomEquivTrunc k m (B ⧸ I) _ Ψ (Ideal.Quotient.mkₐ k I b) = ψB b :=
      DFunLike.congr_fun hΨq b
    rw [hb]; change Φ (AdjoinRoot.truncCoeff (m + 1) (⟨i, hi⟩ : Fin (m + 1)) (ψB b)) =
      AdjoinRoot.truncCoeff (m + 1) (⟨i, hi⟩ : Fin (m + 1))
        (algHomEquivTrunc k m (B ⧸ I) _ (AlgHom.id k _) (q b))
    rw [truncCoeff_algHomEquivTrunc, truncCoeff_algHomEquivTrunc]; exact map_jetGen m q ⟨i, hi⟩ b
  · refine Ideal.Quotient.algHom_ext k ?_
    apply (algHomEquivTrunc k m B _).injective
    have hΦ : Φ.comp mkJ = map m q := rfl
    rw [AlgHom.comp_assoc, hΦ, algHomEquivTrunc_comp_map, hΨq, AlgHom.id_comp]

/-- Polynomial quotient presentation of `HS^m_{(k[x]/I)/k}` by jet polynomials `F_{ℓ, i}`. -/
def mvPolynomialQuotientEquiv {σ Λ : Type*} (m : ℕ) (f : Λ → MvPolynomial σ k) :
    HasseSchmidtAlgebra k m (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k]
      MvPolynomial (σ × Fin (m + 1)) k ⧸
        Ideal.span (Set.range fun li : Λ × Fin (m + 1) ↦ jetPoly m (f li.1) li.2) :=
  (quotientSpanRangeEquiv (k := k) m f).symm.trans <|
    Ideal.quotientEquivAlg _ _ (mvPolynomialEquiv k m σ) <| by
      rw [Ideal.map_span]; congr 1; ext q; simp only [Set.mem_range, Set.mem_image, Prod.exists]
      exact ⟨fun ⟨l, i, h⟩ ↦ ⟨jetGen k m _ i (f l), ⟨l, i, rfl⟩,
          (mvPolynomialEquiv_jetGen m σ i (f l)).trans h⟩,
        fun ⟨_, ⟨l, i, rfl⟩, h⟩ ↦ ⟨l, i, (mvPolynomialEquiv_jetGen m σ i (f l)).symm.trans h⟩⟩

/-- Top-jet Jacobian linearity formula: for `m ≥ 1`, `F_m(y)` is linear in `y_{j, m}`. -/
theorem jetPoly_last_eq {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m) (p : MvPolynomial σ k) :
    jetPoly m p (Fin.last m) = (∑ j : σ,
        MvPolynomial.aeval (fun j' : σ ↦ MvPolynomial.X (j', (0 : Fin (m + 1))))
          (MvPolynomial.pderiv j p) * MvPolynomial.X (j, Fin.last m)) +
        MvPolynomial.aeval
          (fun ji : σ × Fin (m + 1) ↦ if ji.2 = Fin.last m then 0 else MvPolynomial.X ji)
          (jetPoly m p (Fin.last m)) := by
  set P := MvPolynomial (σ × Fin (m + 1)) k
  let ev₀ : P →ₐ[k] P := MvPolynomial.aeval fun ji : σ × Fin (m + 1) ↦
      if ji.2 = Fin.last m then 0 else MvPolynomial.X ji
  let ψ₁ : MvPolynomial σ k →ₐ[k] AdjoinRoot ((X : P[X]) ^ (m + 1)) := mvPolynomialTruncEval k m σ
  let ψ₂ : MvPolynomial σ k →ₐ[k] AdjoinRoot ((X : P[X]) ^ (m + 1)) :=
    (AdjoinRoot.truncMapAlgHom (m + 1) ev₀).comp ψ₁
  let ψ₀ : MvPolynomial σ k →ₐ[k] AdjoinRoot ((X : P[X]) ^ m) :=
    truncComp k m (MvPolynomial σ k) P ψ₁
  have hψ₂ : truncComp k m (MvPolynomial σ k) P ψ₂ = ψ₀ := by
    refine MvPolynomial.algHom_ext fun j ↦ AdjoinRoot.trunc_ext fun i hi ↦ ?_
    have hlt : i < m + 1 := Nat.lt_succ_of_lt hi
    have hne : (⟨i, hlt⟩ : Fin (m + 1)) ≠ Fin.last m := Fin.ne_of_lt hi
    dsimp only [ψ₂, ψ₀, truncComp_apply]
    rw [AdjoinRoot.truncStep_def, AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.le_succ m) hi,
      AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.le_succ m) hi, AlgHom.comp_apply,
      AdjoinRoot.truncCoeff_truncMapAlgHom]
    change ev₀ (jetPoly m (MvPolynomial.X j) ⟨i, hlt⟩) = jetPoly m (MvPolynomial.X j) ⟨i, hlt⟩
    rw [jetPoly_X]; dsimp only [ev₀]; rw [MvPolynomial.aeval_X]; simp [hne]
  let baseZero : MvPolynomial σ k →ₐ[k] P :=
    MvPolynomial.aeval fun j' : σ ↦ MvPolynomial.X (j', (0 : Fin (m + 1)))
  let : Module (MvPolynomial σ k) P := Module.compHom P baseZero.toRingHom
  have hsmul : ∀ (a : MvPolynomial σ k) (r : P),
      a • r = AdjoinRoot.truncCoeff m 0 (ψ₀ a) * r := fun a r ↦ by
    have ha : AdjoinRoot.truncCoeff m 0 (ψ₀ a) = baseZero a := by
      rw [truncComp_apply, AdjoinRoot.truncStep_def,
        AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.le_succ m) (by omega)]
      exact jetPoly_zero_eq_aeval m a
    rw [ha]; rfl
  let D₁ : Derivation k (MvPolynomial σ k) P := subLiftDerivation m hsmul ⟨ψ₁, rfl⟩ ⟨ψ₂, hψ₂⟩ hm
  let Dpart (j : σ) : Derivation k (MvPolynomial σ k) P :=
    { toLinearMap := (LinearMap.mulRight k (MvPolynomial.X (j, Fin.last m) : P)).comp
        (baseZero.toLinearMap.comp (MvPolynomial.pderiv (R := k) j).toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' a b := by
        dsimp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulRight_apply]
        change baseZero (MvPolynomial.pderiv j (a * b)) * MvPolynomial.X (j, Fin.last m) =
          baseZero a * (baseZero (MvPolynomial.pderiv j b) * MvPolynomial.X (j, Fin.last m)) +
            baseZero b * (baseZero (MvPolynomial.pderiv j a) * MvPolynomial.X (j, Fin.last m))
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]; ring }
  let D₂ : Derivation k (MvPolynomial σ k) P := ∑ j : σ, Dpart j
  have hD : D₁ = D₂ := by
    classical refine MvPolynomial.derivation_ext fun j₀ ↦ ?_
    have h₁ : D₁ (MvPolynomial.X j₀) = MvPolynomial.X (j₀, Fin.last m) := by
      rw [show D₁ (MvPolynomial.X j₀) =
        AdjoinRoot.truncCoeff (m + 1) m (ψ₁ (MvPolynomial.X j₀) - ψ₂ (MvPolynomial.X j₀)) from rfl,
        map_sub, AlgHom.comp_apply, AdjoinRoot.truncCoeff_truncMapAlgHom]
      change jetPoly m (MvPolynomial.X j₀) (Fin.last m) -
        ev₀ (jetPoly m (MvPolynomial.X j₀) (Fin.last m)) = _
      rw [jetPoly_X]; dsimp only [ev₀]; rw [MvPolynomial.aeval_X]; simp
    have h₂ : D₂ (MvPolynomial.X j₀) = MvPolynomial.X (j₀, Fin.last m) := by
      have hsum : D₂ (MvPolynomial.X j₀) =
          ∑ j : σ, baseZero (MvPolynomial.pderiv j (MvPolynomial.X j₀)) *
            MvPolynomial.X (j, Fin.last m) := by simp [D₂, Dpart]
      rw [hsum, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [MvPolynomial.pderiv_X_of_ne hj.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact h₁.trans h₂.symm
  have hp : AdjoinRoot.truncCoeff (m + 1) m (ψ₁ p - ψ₂ p) = D₂ p := DFunLike.congr_fun hD p
  rw [map_sub, AlgHom.comp_apply, AdjoinRoot.truncCoeff_truncMapAlgHom] at hp
  change jetPoly m p (Fin.last m) - ev₀ (jetPoly m p (Fin.last m)) = D₂ p at hp
  refine sub_eq_iff_eq_add.mp (hp.trans ?_); simp [D₂, Dpart, baseZero]

end HasseSchmidtAlgebra

end Algebra

end
