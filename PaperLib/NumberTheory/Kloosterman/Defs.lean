module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Duality

import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Real

/-!
# Polymorphic Kloosterman, Twisted Kloosterman, and Salié Sums

Canonical polymorphic `AddChar` and `MulChar` theory of Kloosterman sums, multiplicatively twisted
Kloosterman sums, and Salié sums over finite-unit commutative rings and finite fields, together with
bridges to `AddChar.untwistedKloostermanSum`, `AddChar.twistedKloostermanSum`, and
`Int.kloostermanSum` (`PaperLib.NumberTheory.Sieve.Kloosterman`), symmetries, functoriality,
product-ring and Chinese-remainder multiplicativity, Frobenius invariance, finite-field degenerate
evaluations, first and second moments, and multiplicative Mellin / Gauss-sum convolution identities.

## Main declarations

- `MulChar.compMulEquiv`, `AddChar.kloostermanSum`, `AddChar.mulCharKloostermanSum`,
  `AddChar.salieSum`, `AddChar.kloostermanSum_eq_untwistedKloostermanSum`,
  `AddChar.mulCharKloostermanSum_eq_twistedKloostermanSum`,
  `ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum`: domain transport of multiplicative
  characters and polymorphic Kloosterman, twisted Kloosterman, and Salié sums with bridges over `ℂ`
  and `ZMod c`.
- `AddChar.mulCharKloostermanSum_comm`, `AddChar.kloostermanSum_comm`, `AddChar.salieSum_comm`,
  `AddChar.mulCharKloostermanSum_mul_unit_left`, `AddChar.mulCharKloostermanSum_unit_left`,
  `AddChar.kloostermanSum_mul_unit_swap`, `AddChar.kloostermanSum_unit_left`,
  `AddChar.salieSum_unit_left`, `AddChar.mulCharKloostermanSum_inv_left`,
  `AddChar.kloostermanSum_inv_left`, `AddChar.mulCharKloostermanSum_neg`,
  `AddChar.kloostermanSum_neg`, `AddChar.star_mulCharKloostermanSum_of_norm_eq_one`,
  `AddChar.star_mulCharKloostermanSum`, `AddChar.star_mulCharKloostermanSum_eq_comm`,
  `AddChar.star_kloostermanSum_of_norm_eq_one`, `AddChar.star_kloostermanSum`,
  `AddChar.im_kloostermanSum_eq_zero`, `AddChar.norm_mulCharKloostermanSum_le_card_units`,
  `AddChar.norm_kloostermanSum_le_card_units`, `AddChar.kloostermanSum_ringEquiv`,
  `AddChar.mulCharKloostermanSum_ringEquiv`, `AddChar.salieSum_ringEquiv`,
  `RingHom.map_kloostermanSum`, `RingHom.map_mulCharKloostermanSum`,
  `AddChar.kloostermanSum_prod`, `AddChar.mulCharKloostermanSum_prod`,
  `Int.kloostermanSum_mul_of_coprime_sq`, `AddChar.mulCharKloostermanSum_pow_char`,
  `AddChar.mulCharKloostermanSum_comp_frobenius_symm_pow_char`,
  `AddChar.kloostermanSum_pow_char`, `AddChar.salieSum_pow_char`: symmetries, conjugation, reality,
  triangle inequality, ring transport, product-ring and CRT multiplicativity, and Frobenius.
- `Fintype.sum_eq_zero_add_sum_units`, `gaussSum_eq_sum_units`,
  `AddChar.kloostermanSum_zero_zero_field`, `AddChar.mulCharKloostermanSum_zero_zero_of_ne_one`,
  `AddChar.kloostermanSum_zero_right`, `AddChar.kloostermanSum_zero_left`,
  `AddChar.mulCharKloostermanSum_zero_right`, `AddChar.mulCharKloostermanSum_zero_left`,
  `AddChar.sum_mulCharKloostermanSum_left`, `AddChar.sum_kloostermanSum_left`,
  `AddChar.sum_kloostermanSum_right`, `AddChar.sum_unit_kloostermanSum_right`,
  `AddChar.sum_norm_mulCharKloostermanSum_sq_right`, `AddChar.sum_unit_norm_kloostermanSum_sq`,
  `AddChar.sum_prod_norm_mulCharKloostermanSum_sq`, `AddChar.sum_prod_norm_kloostermanSum_sq`,
  `AddChar.sum_prod_units_norm_kloostermanSum_sq`,
  `AddChar.sum_prod_units_norm_mulCharKloostermanSum_sq_of_ne_one`,
    `AddChar.sum_prod_ne_zero_norm_kloostermanSum_sq`,
    `AddChar.sum_prod_ne_zero_norm_mulCharKloostermanSum_sq_of_ne_one`,
  `AddChar.sum_unit_mulChar_mul_kloostermanSum_eq_gaussSum_sq`,
  `AddChar.card_sub_one_mul_kloostermanSum_eq_sum_gaussSum_sq`: finite-field sum splitting,
  Gauss-sum unit reduction, degenerate values, first and second moments, Mellin and Gauss-sum
  Fourier identities, and `ZMod 5` witnesses.

## References

* Daewoong Cheong, Hunseok Kang, Jinbeom Kim, *The Mattila-Sjölin problem for the k-distance
  over a finite field*, arXiv:2601.00529 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MulChar

/-- `Fintype` instance on `MulChar M R` when `Mˣ` is finite and `R` is an integral domain. -/
noncomputable instance instFintype {M R : Type*} [CommMonoid M] [Finite Mˣ]
    [CommRing R] [IsDomain R] : Fintype (MulChar M R) := Fintype.ofFinite _

/-- Pullback $\chi \circ e$ of a multiplicative character $\chi : N \to R$ along a multiplicative
equivalence $e : M \simeq^* N$. -/
def compMulEquiv {M N R : Type*} [CommMonoid M] [CommMonoid N] [CommMonoidWithZero R]
    (χ : MulChar N R) (e : M ≃* N) : MulChar M R where
  toFun x := χ (e x)
  map_one' := by rw [map_one, MulChar.map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := χ.map_nonunit (mt (MulEquiv.isUnit_map e).mp hx)

/-- Defining function coercion of `MulChar.compMulEquiv`. -/
theorem compMulEquiv_def {M N R : Type*} [CommMonoid M] [CommMonoid N]
    [CommMonoidWithZero R] (χ : MulChar N R) (e : M ≃* N) :
    (χ.compMulEquiv e : M → R) = fun x ↦ χ (e x) := by rfl

/-- Evaluation of `MulChar.compMulEquiv` at an element `x : M`. -/
@[simp, grind =] theorem compMulEquiv_apply {M N R : Type*} [CommMonoid M] [CommMonoid N]
    [CommMonoidWithZero R] (χ : MulChar N R) (e : M ≃* N) (x : M) :
    χ.compMulEquiv e x = χ (e x) := by rfl

end MulChar

/-- Splits a sum over a finite group with zero into the value at `0` plus the sum over units. -/
theorem Fintype.sum_eq_zero_add_sum_units {F M : Type*} [GroupWithZero F] [Fintype F] [Fintype Fˣ]
    [AddCommMonoid M] (f : F → M) : ∑ x : F, f x = f 0 + ∑ u : Fˣ, f (u : F) := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  congr 1
  exact (Fintype.sum_equiv unitsEquivNeZero (fun u : Fˣ ↦ f (u : F))
    (fun x : {x : F // x ≠ 0} ↦ f (x : F)) fun _ ↦ rfl).symm

/-- Rewrites a Gauss sum over a finite field $F$ as a sum over $F^\times$, dropping the vanishing
$x = 0$ term. -/
theorem gaussSum_eq_sum_units {F R : Type*} [Field F] [Fintype F] [Fintype Fˣ] [CommRing R]
    (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSum χ ψ = ∑ u : Fˣ, χ (u : F) * ψ (u : F) := by
  rw [gaussSum, Fintype.sum_eq_zero_add_sum_units, MulChar.map_zero, zero_mul, zero_add]

namespace AddChar

/-! ### 1. Definitions and bridges -/

section Defs

variable {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]

/-- Untwisted Kloosterman sum $K(\psi; a, b) = \sum_{u \in R^\times} \psi(a u + b u^{-1})$
associated to an additive character $\psi : R \to S$ over a commutative ring $R$ with finite unit
group. -/
def kloostermanSum (ψ : AddChar R S) (a b : R) : S := ∑ u : Rˣ, ψ (a * (u : R) + b * ↑u⁻¹)

/-- Defining sum expansion of `AddChar.kloostermanSum`. -/
theorem kloostermanSum_def (ψ : AddChar R S) (a b : R) :
    kloostermanSum ψ a b = ∑ u : Rˣ, ψ (a * (u : R) + b * ↑u⁻¹) := by rfl

/-- Multiplicatively twisted Kloosterman sum
$K(\psi, \chi; a, b) = \sum_{u \in R^\times} \chi(u)\,\psi(a u + b u^{-1})$ associated to an
additive character $\psi : R \to S$ and a multiplicative character $\chi : R \to S$. -/
def mulCharKloostermanSum (ψ : AddChar R S) (χ : MulChar R S) (a b : R) : S :=
  ∑ u : Rˣ, χ (u : R) * ψ (a * (u : R) + b * ↑u⁻¹)

/-- Defining sum expansion of `AddChar.mulCharKloostermanSum`. -/
theorem mulCharKloostermanSum_def (ψ : AddChar R S) (χ : MulChar R S) (a b : R) :
    mulCharKloostermanSum ψ χ a b = ∑ u : Rˣ, χ (u : R) * ψ (a * (u : R) + b * ↑u⁻¹) := by rfl

/-- With trivial multiplicative character $1$, `AddChar.mulCharKloostermanSum` reduces to
`AddChar.kloostermanSum`. -/
@[simp, grind =] theorem mulCharKloostermanSum_one (ψ : AddChar R S) (a b : R) :
    mulCharKloostermanSum ψ 1 a b = kloostermanSum ψ a b := by
  simp [mulCharKloostermanSum_def, kloostermanSum_def]

/-- With trivial additive character $1$, `AddChar.kloostermanSum` equals $|R^\times|$. -/
@[simp, grind =] theorem kloostermanSum_one_left (a b : R) :
    kloostermanSum (1 : AddChar R S) a b = Fintype.card Rˣ := by simp [kloostermanSum_def]

/-- At $(a, b) = (0, 0)$, `AddChar.kloostermanSum` equals $|R^\times|$. -/
@[simp, grind =] theorem kloostermanSum_zero_zero (ψ : AddChar R S) :
    kloostermanSum ψ 0 0 = Fintype.card Rˣ := by simp [kloostermanSum_def]

/-- With trivial additive character $1$, `AddChar.mulCharKloostermanSum` equals the unit sum
$\sum_{u \in R^\times} \chi(u)$. -/
@[simp, grind =] theorem mulCharKloostermanSum_one_left (χ : MulChar R S) (a b : R) :
    mulCharKloostermanSum (1 : AddChar R S) χ a b = ∑ u : Rˣ, χ (u : R) := by
  simp [mulCharKloostermanSum_def]

/-- At $(a, b) = (0, 0)$, `AddChar.mulCharKloostermanSum` equals the unit sum
$\sum_{u \in R^\times} \chi(u)$. -/
@[simp, grind =] theorem mulCharKloostermanSum_zero_zero (ψ : AddChar R S) (χ : MulChar R S) :
    mulCharKloostermanSum ψ χ 0 0 = ∑ u : Rˣ, χ (u : R) := by simp [mulCharKloostermanSum_def]

end Defs

section SalieDef

/-- Salié sum $T(\psi; a, b) = \sum_{u \in F^\times} \chi_F(u)\,\psi(a u + b u^{-1})$ over a finite
field $F$, defined by twisting `AddChar.mulCharKloostermanSum` by `quadraticChar F` cast into the
commutative target ring $S$. -/
noncomputable def salieSum {F S : Type*} [Field F] [Fintype F] [CommRing S]
    (ψ : AddChar F S) (a b : F) : S := by
  classical exact mulCharKloostermanSum ψ ((quadraticChar F).ringHomComp (Int.castRingHom S)) a b

/-- Defining representation of `AddChar.salieSum` as `AddChar.mulCharKloostermanSum` twisted by
`(quadraticChar F).ringHomComp (Int.castRingHom S)`. -/
theorem salieSum_def {F S : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing S]
    (ψ : AddChar F S) (a b : F) :
    salieSum ψ a b =
      mulCharKloostermanSum ψ ((quadraticChar F).ringHomComp (Int.castRingHom S)) a b := by
  simp only [salieSum, mulCharKloostermanSum_def]
  refine Finset.sum_congr (congr_arg (@Finset.univ Fˣ) (Subsingleton.elim _ _)) fun u _ ↦ ?_
  congr 1; simp only [MulChar.ringHomComp_apply]; congr 1
  change @quadraticChar F _ _ (Classical.decEq F) (u : F) = quadraticChar F (u : F)
  simp only [quadraticChar_apply, quadraticCharFun]; split_ifs <;> rfl

/-- Explicit sum expansion of `AddChar.salieSum` over `Fˣ`. -/
theorem salieSum_eq_sum {F S : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing S]
    (ψ : AddChar F S) (a b : F) :
    salieSum ψ a b = ∑ u : Fˣ, (quadraticChar F (u : F) : S) * ψ (a * (u : F) + b * ↑u⁻¹) := by
  rw [salieSum_def, mulCharKloostermanSum_def]; rfl

end SalieDef

section Bridges

variable {R : Type*} [CommRing R] [Fintype Rˣ]

/-- Over `ℂ`, `AddChar.kloostermanSum` agrees with `AddChar.untwistedKloostermanSum`. -/
theorem kloostermanSum_eq_untwistedKloostermanSum (ψ : AddChar R ℂ) (a b : R) :
    kloostermanSum ψ a b = untwistedKloostermanSum ψ a b := by
  rw [kloostermanSum_def, untwistedKloostermanSum_eq_sum]

/-- Over `ℂ`, `AddChar.mulCharKloostermanSum` agrees with `AddChar.twistedKloostermanSum`. -/
theorem mulCharKloostermanSum_eq_twistedKloostermanSum (ψ : AddChar R ℂ) (χ : MulChar R ℂ)
    (a b : R) :
    mulCharKloostermanSum ψ χ a b = twistedKloostermanSum ψ (fun u : Rˣ ↦ χ (u : R)) a b := by
  rw [mulCharKloostermanSum_def, twistedKloostermanSum_def]

end Bridges

end AddChar

namespace ZMod

/-- Over `ZMod c` for nonzero `c`, `AddChar.kloostermanSum` with `ZMod.stdAddChar` agrees with
`Int.kloostermanSum a b c`. -/
theorem kloostermanSum_stdAddChar_eq_intKloostermanSum (c : ℕ) [NeZero c] (a b : ℤ) :
    AddChar.kloostermanSum ZMod.stdAddChar (a : ZMod c) (b : ZMod c) =
      Int.kloostermanSum a b c := by
  rw [AddChar.kloostermanSum_eq_untwistedKloostermanSum, Int.kloostermanSum_def,
    AddChar.untwistedKloostermanSum_def, AddChar.untwistedKloostermanSum_def]
  exact AddChar.twistedKloostermanSum_congr
    (fun x ↦ (ZMod.stdExpChar_eq_stdAddChar c x).symm) (fun _ ↦ rfl) _ _

end ZMod

namespace AddChar

/-! ### 2. Symmetries, functoriality, product multiplicativity, and Frobenius -/

section Symmetries

variable {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]

/-- Parameter-swap symmetry $K(\psi, \chi; a, b) = K(\psi, \chi^{-1}; b, a)$ for
`AddChar.mulCharKloostermanSum`. -/
theorem mulCharKloostermanSum_comm {T : Type*} [CommRing T]
    (ψ : AddChar R T) (χ : MulChar R T) (a b : R) :
    mulCharKloostermanSum ψ χ a b = mulCharKloostermanSum ψ χ⁻¹ b a := by
  simp only [mulCharKloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ fun u ↦ ?_
  simp only [Equiv.inv_apply, inv_inv]
  rw [MulChar.inv_apply, Ring.inverse_unit, inv_inv, add_comm (a * (u : R))]

/-- Parameter-swap symmetry $K(\psi; a, b) = K(\psi; b, a)$ for `AddChar.kloostermanSum`. -/
theorem kloostermanSum_comm (ψ : AddChar R S) (a b : R) :
    kloostermanSum ψ a b = kloostermanSum ψ b a := by
  simp only [kloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.inv Rˣ) _ _ fun u ↦ ?_
  simp only [Equiv.inv_apply, inv_inv]; rw [add_comm (a * (u : R))]

/-- Parameter-swap symmetry $T(\psi; a, b) = T(\psi; b, a)$ for `AddChar.salieSum`, since the
quadratic character is self-inverse. -/
theorem salieSum_comm {F T : Type*} [Field F] [Fintype F] [CommRing T]
    (ψ : AddChar F T) (a b : F) : salieSum ψ a b = salieSum ψ b a := by
  classical
  have hq : (((quadraticChar F).ringHomComp (Int.castRingHom T)).IsQuadratic) :=
    (quadraticChar_isQuadratic F).comp _
  rw [salieSum_def, salieSum_def, mulCharKloostermanSum_comm, hq.inv]

/-- Opposite unit scaling $K(\psi, \chi; a v, b v^{-1}) = \chi^{-1}(v)\,K(\psi, \chi; a, b)$ for
$v \in R^\times$. -/
theorem mulCharKloostermanSum_mul_unit {T : Type*} [CommRing T]
    (ψ : AddChar R T) (χ : MulChar R T) (v : Rˣ) (a b : R) :
    mulCharKloostermanSum ψ χ (a * (v : R)) (b * ↑v⁻¹) =
      χ⁻¹ (v : R) * mulCharKloostermanSum ψ χ a b := by
  simp only [mulCharKloostermanSum_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  change χ (u : R) * ψ (a * (v : R) * (u : R) + b * ↑v⁻¹ * ↑u⁻¹) =
    χ⁻¹ (v : R) * (χ ((v * u : Rˣ) : R) * ψ (a * ((v * u : Rˣ) : R) + b * ↑(v * u)⁻¹))
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, ← mul_assoc, ← mul_assoc,
    ← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply_coe, one_mul]
  exact congrArg (χ (u : R) * ·) (congrArg ψ (by ring))

/-- Unit transfer $K(\psi, \chi; a v, b) = \chi^{-1}(v)\,K(\psi, \chi; a, b v)$ for
$v \in R^\times$. -/
theorem mulCharKloostermanSum_mul_unit_left {T : Type*} [CommRing T]
    (ψ : AddChar R T) (χ : MulChar R T) (v : Rˣ) (a b : R) :
    mulCharKloostermanSum ψ χ (a * (v : R)) b =
      χ⁻¹ (v : R) * mulCharKloostermanSum ψ χ a (b * (v : R)) := by
  have h := mulCharKloostermanSum_mul_unit ψ χ v a (b * (v : R))
  rwa [mul_assoc, Units.mul_inv, mul_one] at h

/-- Single-parameter normalization $K(\psi, \chi; v, b) = \chi^{-1}(v)\,K(\psi, \chi; 1, v b)$ for
$v \in R^\times$. -/
theorem mulCharKloostermanSum_unit_left {T : Type*} [CommRing T]
    (ψ : AddChar R T) (χ : MulChar R T) (v : Rˣ) (b : R) :
    mulCharKloostermanSum ψ χ (v : R) b =
      χ⁻¹ (v : R) * mulCharKloostermanSum ψ χ 1 ((v : R) * b) := by
  simpa [mul_comm b (v : R)] using mulCharKloostermanSum_mul_unit_left ψ χ v 1 b

/-- Opposite unit scaling $K(\psi; a v, b v^{-1}) = K(\psi; a, b)$ for $v \in R^\times$. -/
theorem kloostermanSum_mul_unit (ψ : AddChar R S) (v : Rˣ) (a b : R) :
    kloostermanSum ψ (a * (v : R)) (b * ↑v⁻¹) = kloostermanSum ψ a b := by
  simp only [kloostermanSum_def]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  change ψ (a * (v : R) * (u : R) + b * ↑v⁻¹ * ↑u⁻¹) =
    ψ (a * ((v * u : Rˣ) : R) + b * ↑(v * u)⁻¹)
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]; exact congrArg ψ (by ring)

/-- Unit transfer $K(\psi; a v, b) = K(\psi; a, b v)$ for $v \in R^\times$. -/
theorem kloostermanSum_mul_unit_swap (ψ : AddChar R S) (v : Rˣ) (a b : R) :
    kloostermanSum ψ (a * (v : R)) b = kloostermanSum ψ a (b * (v : R)) := by
  have h := kloostermanSum_mul_unit ψ v a (b * (v : R))
  rwa [mul_assoc, Units.mul_inv, mul_one] at h

/-- Single-parameter normalization $K(\psi; v, b) = K(\psi; 1, v b)$ for $v \in R^\times$. -/
theorem kloostermanSum_unit_left (ψ : AddChar R S) (v : Rˣ) (b : R) :
    kloostermanSum ψ (v : R) b = kloostermanSum ψ 1 ((v : R) * b) := by
  simpa [mul_comm b (v : R)] using kloostermanSum_mul_unit_swap ψ v 1 b

/-- Single-parameter normalization $T(\psi; v, b) = \chi_F(v)\,T(\psi; 1, v b)$ for a unit
$v \in F^\times$ in a finite field $F$. -/
theorem salieSum_unit_left {F T : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing T]
    (ψ : AddChar F T) (v : Fˣ) (b : F) :
    salieSum ψ (v : F) b = (quadraticChar F (v : F) : T) * salieSum ψ 1 ((v : F) * b) := by
  have hq : (((quadraticChar F).ringHomComp (Int.castRingHom T)).IsQuadratic) :=
    (quadraticChar_isQuadratic F).comp _
  rw [salieSum_def, salieSum_def, mulCharKloostermanSum_unit_left, hq.inv,
    MulChar.ringHomComp_apply, Int.coe_castRingHom]

/-- Additive-character inversion $K(\psi^{-1}, \chi; a, b) = K(\psi, \chi; -a, -b)$. -/
theorem mulCharKloostermanSum_inv_left (ψ : AddChar R S) (χ : MulChar R S) (a b : R) :
    mulCharKloostermanSum ψ⁻¹ χ a b = mulCharKloostermanSum ψ χ (-a) (-b) := by
  simp only [mulCharKloostermanSum_def, inv_apply]
  exact Finset.sum_congr rfl fun u _ ↦ congrArg (χ (u : R) * ·) (congrArg ψ (by ring))

/-- Additive-character inversion $K(\psi^{-1}; a, b) = K(\psi; -a, -b)$. -/
theorem kloostermanSum_inv_left (ψ : AddChar R S) (a b : R) :
    kloostermanSum ψ⁻¹ a b = kloostermanSum ψ (-a) (-b) := by
  simp only [kloostermanSum_def, inv_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg ψ (by ring)

/-- Simultaneous parameter negation $K(\psi, \chi; -a, -b) = \chi(-1)\,K(\psi, \chi; a, b)$. -/
theorem mulCharKloostermanSum_neg (ψ : AddChar R S) (χ : MulChar R S) (a b : R) :
    mulCharKloostermanSum ψ χ (-a) (-b) = χ (-1) * mulCharKloostermanSum ψ χ a b := by
  simp only [mulCharKloostermanSum_def, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.neg Rˣ) _ _ fun u ↦ ?_).symm
  simp only [Equiv.neg_apply, inv_neg, Units.val_neg]
  rw [show -(u : R) = (-1 : R) * (u : R) by ring, map_mul, mul_assoc]
  exact congrArg (χ (-1) * ·) (congrArg (χ (u : R) * ·) (congrArg ψ (by ring)))

/-- Simultaneous parameter negation invariance $K(\psi; -a, -b) = K(\psi; a, b)$. -/
theorem kloostermanSum_neg (ψ : AddChar R S) (a b : R) :
    kloostermanSum ψ (-a) (-b) = kloostermanSum ψ a b := by
  simp only [kloostermanSum_def]
  refine (Fintype.sum_equiv (Equiv.neg Rˣ) _ _ fun u ↦ ?_).symm
  simp only [Equiv.neg_apply, inv_neg, Units.val_neg]; exact congrArg ψ (by ring)

end Symmetries

section ComplexAndNorm

/-- Complex conjugation of `AddChar.mulCharKloostermanSum` over any commutative ring with finite
unit group when $\psi$ takes values on the unit circle:
$\overline{K(\psi, \chi; a, b)} = K(\psi^{-1}, \chi^{-1}; a, b)$ and equals
$\chi(-1)\,K(\psi, \chi; b, a)$. -/
theorem star_mulCharKloostermanSum_of_norm_eq_one {R : Type*} [CommRing R] [Fintype Rˣ]
    {ψ : AddChar R ℂ} (hψ : ∀ x : R, ‖ψ x‖ = 1) (χ : MulChar R ℂ) (a b : R) :
    star (mulCharKloostermanSum ψ χ a b) = mulCharKloostermanSum ψ⁻¹ χ⁻¹ a b ∧
      mulCharKloostermanSum ψ⁻¹ χ⁻¹ a b = χ (-1) * mulCharKloostermanSum ψ χ b a := by
  have hψinv (x : R) : star (ψ x) = ψ⁻¹ x := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (hψ x), inv_apply, ψ.map_neg_eq_inv]
  refine ⟨?_, ?_⟩
  · simp only [mulCharKloostermanSum_def, star_sum, star_mul, MulChar.star_apply', hψinv, mul_comm]
  · have hneg1 : χ⁻¹ (-1 : R) = χ (-1 : R) := by
      rw [show (-1 : R) = ((-1 : Rˣ) : R) by simp, MulChar.inv_apply, Ring.inverse_unit,
        inv_neg, inv_one]
    rw [mulCharKloostermanSum_inv_left, mulCharKloostermanSum_neg, hneg1,
      ← mulCharKloostermanSum_comm]

/-- Complex conjugation of `AddChar.mulCharKloostermanSum` over a finite commutative ring:
$\overline{K(\psi, \chi; a, b)} = K(\psi, \chi^{-1}; -a, -b)$. -/
theorem star_mulCharKloostermanSum {R : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (χ : MulChar R ℂ) (a b : R) :
    star (mulCharKloostermanSum ψ χ a b) = mulCharKloostermanSum ψ χ⁻¹ (-a) (-b) := by
  rw [(star_mulCharKloostermanSum_of_norm_eq_one ψ.norm_apply χ a b).1,
    mulCharKloostermanSum_inv_left]

/-- Swapped-parameter conjugation identity
$\overline{K(\psi, \chi; a, b)} = \chi(-1)\,K(\psi, \chi; b, a)$ over a finite commutative ring. -/
theorem star_mulCharKloostermanSum_eq_comm {R : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (χ : MulChar R ℂ) (a b : R) :
    star (mulCharKloostermanSum ψ χ a b) = χ (-1) * mulCharKloostermanSum ψ χ b a := by
  have h := star_mulCharKloostermanSum_of_norm_eq_one ψ.norm_apply χ a b
  exact h.1.trans h.2

/-- Reality of untwisted complex Kloosterman sums over any commutative ring with finite unit group
when $\psi$ takes values on the unit circle: $\overline{K(\psi; a, b)} = K(\psi; a, b)$. -/
theorem star_kloostermanSum_of_norm_eq_one {R : Type*} [CommRing R] [Fintype Rˣ]
    {ψ : AddChar R ℂ} (hψ : ∀ x : R, ‖ψ x‖ = 1) (a b : R) :
    star (kloostermanSum ψ a b) = kloostermanSum ψ a b := by
  have h := star_mulCharKloostermanSum_of_norm_eq_one hψ 1 a b
  simpa [MulChar.one_apply isUnit_one.neg, kloostermanSum_comm ψ b a] using h.1.trans h.2

/-- Reality of untwisted complex Kloosterman sums over a finite commutative ring:
$\overline{K(\psi; a, b)} = K(\psi; a, b)$. -/
@[simp, grind =] theorem star_kloostermanSum {R : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a b : R) : star (kloostermanSum ψ a b) = kloostermanSum ψ a b :=
  star_kloostermanSum_of_norm_eq_one ψ.norm_apply a b

/-- Untwisted complex Kloosterman sums over a finite commutative ring have zero imaginary part. -/
@[simp, grind =] theorem im_kloostermanSum_eq_zero {R : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a b : R) : (kloostermanSum ψ a b).im = 0 := by
  have h := star_kloostermanSum ψ a b; rwa [RCLike.star_def, Complex.conj_eq_iff_im] at h

/-- Triangle inequality $\|K(\psi, \chi; a, b)\| \le |R^\times|$ over any finite commutative ring
$R$ and normed commutative ring $S$ with multiplicative norm. -/
theorem norm_mulCharKloostermanSum_le_card_units {R S : Type*} [CommRing R] [Finite R]
    [Fintype Rˣ] [NormedCommRing S] [NormMulClass S] [NormOneClass S]
    (ψ : AddChar R S) (χ : MulChar R S) (a b : R) :
    ‖mulCharKloostermanSum ψ χ a b‖ ≤ Fintype.card Rˣ := by
  rw [mulCharKloostermanSum_def]
  have hterm (u : Rˣ) : ‖χ (u : R) * ψ (a * (u : R) + b * ↑u⁻¹)‖ ≤ 1 := by
    rw [norm_mul, ψ.norm_apply]
    have hχ : IsOfFinOrder (χ (u : R)) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Fintype.card Rˣ, Fintype.card_pos,
        by rw [← χ.pow_apply_coe, χ.pow_card_eq_one, MulChar.one_apply_coe]⟩
    rw [hχ.norm_eq_one, one_mul]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ hterm u).trans (by simp))

/-- Triangle inequality $\|K(\psi; a, b)\| \le |R^\times|$ over any finite commutative ring $R$
and normed commutative ring $S$ with multiplicative norm. -/
theorem norm_kloostermanSum_le_card_units {R S : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    [NormedCommRing S] [NormMulClass S] [NormOneClass S] (ψ : AddChar R S) (a b : R) :
    ‖kloostermanSum ψ a b‖ ≤ Fintype.card Rˣ := by
  rw [kloostermanSum_def]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ (ψ.norm_apply _).le).trans (by simp))

end ComplexAndNorm

section FunctorialityAndProd

/-- Invariance of `AddChar.kloostermanSum` under a ring isomorphism $e : R_1 \simeq+* R_2$. -/
theorem kloostermanSum_ringEquiv {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂] [Fintype R₁ˣ]
    [Fintype R₂ˣ] [CommSemiring S] (e : R₁ ≃+* R₂) (ψ : AddChar R₂ S) (a b : R₁) :
    kloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) a b = kloostermanSum ψ (e a) (e b) := by
  simp only [kloostermanSum_def, compAddMonoidHom_apply]
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun u ↦ ?_
  have he (x : R₁) : e.toAddMonoidHom x = e x := rfl
  have hu : (((Units.mapEquiv e.toMulEquiv).toEquiv u : R₂ˣ) : R₂) = e (u : R₁) := rfl
  have huinv : ((↑((Units.mapEquiv e.toMulEquiv).toEquiv u)⁻¹ : R₂ˣ) : R₂) = e ↑u⁻¹ := rfl
  rw [he, hu, huinv, ← map_mul, ← map_mul, ← map_add]

/-- Ring-isomorphism invariance of `AddChar.mulCharKloostermanSum` along $e : R_1 \simeq+* R_2$. -/
theorem mulCharKloostermanSum_ringEquiv {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂] [Fintype R₁ˣ]
    [Fintype R₂ˣ] [CommSemiring S] (e : R₁ ≃+* R₂) (ψ : AddChar R₂ S) (χ : MulChar R₁ S)
    (χ' : MulChar R₂ S)
    (hχ : ∀ x : R₁, χ x = χ' (e x)) (a b : R₁) :
    mulCharKloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) χ a b =
      mulCharKloostermanSum ψ χ' (e a) (e b) := by
  simp only [mulCharKloostermanSum_def, compAddMonoidHom_apply]
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun u ↦ ?_
  have he (x : R₁) : e.toAddMonoidHom x = e x := rfl
  have hu : (((Units.mapEquiv e.toMulEquiv).toEquiv u : R₂ˣ) : R₂) = e (u : R₁) := rfl
  have huinv : ((↑((Units.mapEquiv e.toMulEquiv).toEquiv u)⁻¹ : R₂ˣ) : R₂) = e ↑u⁻¹ := rfl
  rw [hχ, he, hu, huinv, ← map_mul, ← map_mul, ← map_add]

/-- Invariance of `AddChar.salieSum` under a ring isomorphism $e : F_1 \simeq+* F_2$ between finite
fields. -/
theorem salieSum_ringEquiv {F₁ F₂ S : Type*} [Field F₁] [Field F₂] [Fintype F₁] [Fintype F₂]
    [CommRing S] (e : F₁ ≃+* F₂) (ψ : AddChar F₂ S) (a b : F₁) :
    salieSum (ψ.compAddMonoidHom e.toAddMonoidHom) a b = salieSum ψ (e a) (e b) := by
  classical
  rw [salieSum_def, salieSum_def]
  refine mulCharKloostermanSum_ringEquiv e ψ _ _ (fun x ↦ ?_) a b
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]; congr 1
  by_cases hx : x = 0
  · subst hx; simp
  · have hex : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
    have hsq : IsSquare (e x) ↔ IsSquare x :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by rw [map_mul, e.apply_symm_apply, ← hy])⟩,
        fun ⟨y, hy⟩ ↦ ⟨e y, by rw [hy, map_mul]⟩⟩
    by_cases hs : IsSquare x
    · rw [(quadraticChar_one_iff_isSquare hx).mpr hs,
        (quadraticChar_one_iff_isSquare hex).mpr (hsq.mpr hs)]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs,
        quadraticChar_neg_one_iff_not_isSquare.mpr (mt hsq.mp hs)]

/-- Mapping `AddChar.kloostermanSum` along a ring homomorphism $f : S_1 \to+* S_2$ of the target
coefficients. -/
theorem _root_.RingHom.map_kloostermanSum {R S₁ S₂ : Type*} [CommRing R] [Fintype Rˣ]
    [CommSemiring S₁] [CommSemiring S₂] (f : S₁ →+* S₂) (ψ : AddChar R S₁) (a b : R) :
    f (kloostermanSum ψ a b) = kloostermanSum (f.toMonoidHom.compAddChar ψ) a b := by
  simp [kloostermanSum_def, map_sum]

/-- Mapping `AddChar.mulCharKloostermanSum` along a ring homomorphism $f : S_1 \to+* S_2$ of the
target coefficients. -/
theorem _root_.RingHom.map_mulCharKloostermanSum {R S₁ S₂ : Type*} [CommRing R] [Fintype Rˣ]
    [CommRing S₁] [CommRing S₂] (f : S₁ →+* S₂) (ψ : AddChar R S₁) (χ : MulChar R S₁) (a b : R) :
    f (mulCharKloostermanSum ψ χ a b) =
      mulCharKloostermanSum (f.toMonoidHom.compAddChar ψ) (χ.ringHomComp f) a b := by
  simp [mulCharKloostermanSum_def, map_sum]

/-- Product-ring multiplicativity of `AddChar.mulCharKloostermanSum` along `R₁ × R₂`. -/
theorem mulCharKloostermanSum_prod {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂] [Fintype R₁ˣ]
    [Fintype R₂ˣ] [Fintype (R₁ × R₂)ˣ] [CommSemiring S] (ψ₁ : AddChar R₁ S) (ψ₂ : AddChar R₂ S)
    (χ₁ : MulChar R₁ S) (χ₂ : MulChar R₂ S) (a b : R₁ × R₂) :
    mulCharKloostermanSum
        (ψ₁.compAddMonoidHom (AddMonoidHom.fst R₁ R₂) *
          ψ₂.compAddMonoidHom (AddMonoidHom.snd R₁ R₂))
        (MulChar.ofUnitHom
          (((χ₁.toUnitHom.comp (MonoidHom.fst R₁ˣ R₂ˣ)) *
              (χ₂.toUnitHom.comp (MonoidHom.snd R₁ˣ R₂ˣ))).comp
            MulEquiv.prodUnits.toMonoidHom)) a b =
      mulCharKloostermanSum ψ₁ χ₁ a.1 b.1 * mulCharKloostermanSum ψ₂ χ₂ a.2 b.2 := by
  simp only [mulCharKloostermanSum_def]; rw [Finset.sum_mul_sum]
  refine (Fintype.sum_equiv MulEquiv.prodUnits.toEquiv _
    (fun u : R₁ˣ × R₂ˣ ↦
      (χ₁ (u.1 : R₁) * ψ₁ (a.1 * (u.1 : R₁) + b.1 * ↑u.1⁻¹)) *
        (χ₂ (u.2 : R₂) * ψ₂ (a.2 * (u.2 : R₂) + b.2 * ↑u.2⁻¹))) fun u ↦ ?_).trans
    (Fintype.sum_prod_type _)
  rw [MulChar.ofUnitHom_coe]
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.coe_fst, MonoidHom.coe_snd, Units.val_mul, MulChar.coe_toUnitHom,
    FunLike.coe_mul, Pi.mul_apply, compAddMonoidHom_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd]
  change (χ₁ ((MulEquiv.prodUnits.toEquiv u).1 : R₁) *
      χ₂ ((MulEquiv.prodUnits.toEquiv u).2 : R₂)) *
    (ψ₁ (a.1 * ((MulEquiv.prodUnits.toEquiv u).1 : R₁) +
        b.1 * ↑(MulEquiv.prodUnits.toEquiv u).1⁻¹) *
      ψ₂ (a.2 * ((MulEquiv.prodUnits.toEquiv u).2 : R₂) +
        b.2 * ↑(MulEquiv.prodUnits.toEquiv u).2⁻¹)) = _
  ring

/-- Product-ring multiplicativity of `AddChar.kloostermanSum` along `R₁ × R₂`. -/
theorem kloostermanSum_prod {R₁ R₂ S : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] [Fintype (R₁ × R₂)ˣ] [CommSemiring S]
    (ψ₁ : AddChar R₁ S) (ψ₂ : AddChar R₂ S) (a b : R₁ × R₂) :
    kloostermanSum
        (ψ₁.compAddMonoidHom (AddMonoidHom.fst R₁ R₂) *
          ψ₂.compAddMonoidHom (AddMonoidHom.snd R₁ R₂)) a b =
      kloostermanSum ψ₁ a.1 b.1 * kloostermanSum ψ₂ a.2 b.2 := by
  simp only [kloostermanSum_def]; rw [Finset.sum_mul_sum]
  refine (Fintype.sum_equiv MulEquiv.prodUnits.toEquiv _
    (fun u : R₁ˣ × R₂ˣ ↦
      ψ₁ (a.1 * (u.1 : R₁) + b.1 * ↑u.1⁻¹) *
        ψ₂ (a.2 * (u.2 : R₂) + b.2 * ↑u.2⁻¹)) fun u ↦ ?_).trans
    (Fintype.sum_prod_type _)
  simp only [FunLike.coe_mul, Pi.mul_apply, compAddMonoidHom_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd]; rfl

/-- **Chinese-remainder squared-inverse factorization of `Int.kloostermanSum`**:
$S(a, b; q_1 q_2) = S(a, b \bar{q}_2^2; q_1)\,S(a, b \bar{q}_1^2; q_2)$ for coprime
$q_1, q_2 \in \mathbb{N}$ with $q_2 \bar{q}_2 \equiv 1 \pmod{q_1}$ and
$q_1 \bar{q}_1 \equiv 1 \pmod{q_2}$. -/
theorem _root_.Int.kloostermanSum_mul_of_coprime_sq {q₁ q₂ : ℕ} {qbar₂ qbar₁ : ℤ}
    (hcop : Nat.Coprime q₁ q₂) (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)])
    (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)]) (a b : ℤ) :
    Int.kloostermanSum a b (q₁ * q₂) =
      Int.kloostermanSum a (b * qbar₂ ^ 2) q₁ * Int.kloostermanSum a (b * qbar₁ ^ 2) q₂ := by
  have hcop₂ : Nat.Coprime qbar₂.natAbs q₁ := by
    rcases Int.modEq_iff_dvd.mp h₁.symm with ⟨k, hk⟩
    have hc : IsCoprime qbar₂ (q₁ : ℤ) := ⟨q₂, -k, by linarith⟩
    simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp hc
  have hcop₁ : Nat.Coprime qbar₁.natAbs q₂ := by
    rcases Int.modEq_iff_dvd.mp h₂.symm with ⟨k, hk⟩
    have hc : IsCoprime qbar₁ (q₂ : ℤ) := ⟨q₁, -k, by linarith⟩
    simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp hc
  rw [Int.kloostermanSum_mul_of_coprime hcop h₁ h₂ a b,
    Int.kloostermanSum_mul_unit_swap hcop₂ a (b * qbar₂),
    Int.kloostermanSum_mul_unit_swap hcop₁ a (b * qbar₁)]
  simp only [mul_assoc, ← sq]

end FunctorialityAndProd

section Frobenius

/-- Frobenius invariance $K(\psi, \chi; a^p, b^p) = K(\psi, \chi^p; a, b)$ over a finite field $F$
of characteristic $p$ whenever $\psi(x^p) = \psi(x)$ for all $x \in F$. -/
theorem mulCharKloostermanSum_pow_char {F S : Type*} [Field F] [Finite F] [Fintype Fˣ]
    [CommSemiring S] {p : ℕ} [CharP F p]
    {ψ : AddChar F S} (hψ : ∀ x : F, ψ (x ^ p) = ψ x) (χ : MulChar F S) (a b : F) :
    mulCharKloostermanSum ψ χ (a ^ p) (b ^ p) = mulCharKloostermanSum ψ (χ ^ p) a b := by
  let _ := Fintype.ofFinite F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let e : F ≃+* F := frobeniusEquiv F p
  simp only [mulCharKloostermanSum_def]
  refine (Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun u ↦ ?_).symm
  have hu : (((Units.mapEquiv e.toMulEquiv).toEquiv u : Fˣ) : F) = (u : F) ^ p := rfl
  have huinv : ((↑((Units.mapEquiv e.toMulEquiv).toEquiv u)⁻¹ : Fˣ) : F) = (↑u⁻¹ : F) ^ p := rfl
  rw [MulChar.pow_apply_coe, ← map_pow, hu, huinv, ← mul_pow, ← mul_pow, ← add_pow_char, hψ]

/-- Inverse-Frobenius twisted invariance
$K(\psi, \chi \circ \sigma_p^{-1}; a^p, b^p) = K(\psi, \chi; a, b)$ over a finite field $F$ of
prime characteristic $p$ whenever $\psi(x^p) = \psi(x)$ for all $x \in F$. -/
theorem mulCharKloostermanSum_comp_frobenius_symm_pow_char {F S : Type*} [Field F] [Finite F]
    [Fintype Fˣ] [CommSemiring S] {p : ℕ} [Fact p.Prime] [CharP F p]
    {ψ : AddChar F S} (hψ : ∀ x : F, ψ (x ^ p) = ψ x) (χ : MulChar F S) (a b : F) :
    mulCharKloostermanSum ψ (χ.compMulEquiv (frobeniusEquiv F p).symm.toMulEquiv) (a ^ p) (b ^ p) =
      mulCharKloostermanSum ψ χ a b := by
  let _ := Fintype.ofFinite F
  have hpow : (χ.compMulEquiv (frobeniusEquiv F p).symm.toMulEquiv) ^ p = χ := by
    ext u; rw [MulChar.pow_apply_coe, ← map_pow, MulChar.compMulEquiv_apply]
    exact congrArg χ (frobeniusEquiv_symm_pow F p (u : F))
  rw [mulCharKloostermanSum_pow_char hψ, hpow]

/-- Frobenius invariance $K(\psi; a^p, b^p) = K(\psi; a, b)$ over a finite field $F$ of
characteristic $p$ whenever $\psi(x^p) = \psi(x)$ for all $x \in F$. -/
theorem kloostermanSum_pow_char {F S : Type*} [Field F] [Finite F] [Fintype Fˣ] [CommSemiring S]
    {p : ℕ} [CharP F p] {ψ : AddChar F S} (hψ : ∀ x : F, ψ (x ^ p) = ψ x) (a b : F) :
    kloostermanSum ψ (a ^ p) (b ^ p) = kloostermanSum ψ a b := by
  rw [← mulCharKloostermanSum_one, mulCharKloostermanSum_pow_char hψ 1 a b, one_pow,
    mulCharKloostermanSum_one]

/-- Frobenius invariance $T(\psi; a^p, b^p) = T(\psi; a, b)$ of Salié sums over a finite field $F$
of odd characteristic $p$ whenever $\psi(x^p) = \psi(x)$ for all $x \in F$. -/
theorem salieSum_pow_char {F S : Type*} [Field F] [Fintype F] [CommRing S]
    {p : ℕ} [CharP F p] (hp2 : p ≠ 2) {ψ : AddChar F S} (hψ : ∀ x : F, ψ (x ^ p) = ψ x)
    (a b : F) : salieSum ψ (a ^ p) (b ^ p) = salieSum ψ a b := by
  classical
  have hodd : Odd p := (CharP.char_is_prime F p).odd_of_ne_two hp2
  have hq : (((quadraticChar F).ringHomComp (Int.castRingHom S)).IsQuadratic) :=
    (quadraticChar_isQuadratic F).comp _
  rw [salieSum_def, salieSum_def, mulCharKloostermanSum_pow_char hψ, hq.pow_odd hodd]

end Frobenius

/-! ### 3. Finite-field degenerate evaluations, moments, and Gauss-sum Fourier identity -/

section DegenerateField

/-- Over a finite field $F$, $K(\psi; 0, 0) = |F| - 1$ in any commutative target ring. -/
theorem kloostermanSum_zero_zero_field {F T : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    [CommRing T] (ψ : AddChar F T) :
    kloostermanSum ψ 0 0 = (Fintype.card F : T) - 1 := by
  rw [kloostermanSum_zero_zero, ← Nat.card_eq_fintype_card, Nat.card_units,
    Nat.card_eq_fintype_card]
  have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; rfl

/-- Over a finite field $F$, $K(\psi, \chi; 0, 0) = 0$ when $\chi \ne 1$ and the target ring is an
integral domain. -/
theorem mulCharKloostermanSum_zero_zero_of_ne_one {F S : Type*} [Field F] [Finite F] [Fintype Fˣ]
    [CommRing S] [IsDomain S] (ψ : AddChar F S) {χ : MulChar F S} (hχ : χ ≠ 1) :
    mulCharKloostermanSum ψ χ 0 0 = 0 := by
  let _ := Fintype.ofFinite F
  have hg := gaussSum_eq_sum_units χ (1 : AddChar F S)
  simp only [one_apply, mul_one] at hg
  rw [mulCharKloostermanSum_zero_zero, ← hg, gaussSum_one_right hχ]

/-- Over a finite field $F$, $K(\psi; a, 0) = -1$ for $a \ne 0$ and $\psi \ne 1$ valued in an
integral domain. -/
theorem kloostermanSum_zero_right {F S : Type*} [Field F] [Finite F] [Fintype Fˣ]
    [CommRing S] [IsDomain S] {ψ : AddChar F S} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    kloostermanSum ψ a 0 = -1 := by
  let _ := Fintype.ofFinite F
  have hsum : ∑ x : F, ψ (a * x) = 0 := by
    simpa [mulShift_apply] using sum_eq_zero_of_ne_one ((IsPrimitive.of_ne_one hψ) ha)
  have h := Fintype.sum_eq_zero_add_sum_units (fun x : F ↦ ψ (a * x))
  rw [hsum, mul_zero, ψ.map_zero_eq_one] at h
  rw [kloostermanSum_def]; simp only [zero_mul, add_zero]
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Over a finite field $F$, $K(\psi; 0, b) = -1$ for $b \ne 0$ and $\psi \ne 1$ valued in an
integral domain. -/
theorem kloostermanSum_zero_left {F S : Type*} [Field F] [Finite F] [Fintype Fˣ]
    [CommRing S] [IsDomain S] {ψ : AddChar F S} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    kloostermanSum ψ 0 b = -1 := by
  rw [kloostermanSum_comm, kloostermanSum_zero_right hψ hb]

variable {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]

/-- Over a finite field $F$, $K(\psi, \chi; a, 0) = \chi^{-1}(a)\,g(\chi, \psi)$ for $a \ne 0$. -/
theorem mulCharKloostermanSum_zero_right {T : Type*} [CommRing T]
    (ψ : AddChar F T) (χ : MulChar F T) {a : F} (ha : a ≠ 0) :
    mulCharKloostermanSum ψ χ a 0 = χ⁻¹ a * gaussSum χ ψ := by
  have hg : gaussSum χ (ψ.mulShift a) = ∑ u : Fˣ, χ (u : F) * ψ (a * (u : F)) := by
    rw [gaussSum_eq_sum_units]; rfl
  have hshift := gaussSum_mulShift_eq χ ψ (Units.mk0 a ha)
  change gaussSum χ (ψ.mulShift a) = χ⁻¹ a * gaussSum χ ψ at hshift
  rw [← hshift, hg, mulCharKloostermanSum_def]; simp only [zero_mul, add_zero]

/-- Over a finite field $F$, $K(\psi, \chi; 0, b) = \chi(b)\,g(\chi^{-1}, \psi)$ for $b \ne 0$. -/
theorem mulCharKloostermanSum_zero_left {T : Type*} [CommRing T]
    (ψ : AddChar F T) (χ : MulChar F T) {b : F} (hb : b ≠ 0) :
    mulCharKloostermanSum ψ χ 0 b = χ b * gaussSum χ⁻¹ ψ := by
  rw [mulCharKloostermanSum_comm, mulCharKloostermanSum_zero_right ψ χ⁻¹ hb, inv_inv]

end DegenerateField

section MomentsAndFourier

variable {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]

/-- Vanishing left first moment $\sum_{a \in F} K(\psi, \chi; a, b) = 0$ over a finite field $F$
for nontrivial $\psi \ne 1$ valued in an integral domain $S$. -/
theorem sum_mulCharKloostermanSum_left {S : Type*} [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (χ : MulChar F S) (b : F) :
    ∑ a : F, mulCharKloostermanSum ψ χ a b = 0 := by
  have hprim : ψ.IsPrimitive := IsPrimitive.of_ne_one hψ
  simp_rw [mulCharKloostermanSum_def]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hterm (a : F) :
      χ (u : F) * ψ (a * (u : F) + b * ↑u⁻¹) =
        ψ (a * (u : F)) * (χ (u : F) * ψ (b * ↑u⁻¹)) := by rw [ψ.map_add_eq_mul]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : ∑ a : F, ψ (a * (u : F)) = 0 := by
    simpa [mulShift_apply, mul_comm (u : F)] using sum_eq_zero_of_ne_one (hprim u.ne_zero)
  rw [hsum, zero_mul]

/-- Vanishing right first moment $\sum_{b \in F} K(\psi, \chi; a, b) = 0$ over a finite field $F$
for nontrivial $\psi \ne 1$ valued in an integral domain $S$. -/
theorem sum_mulCharKloostermanSum_right {S : Type*} [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (χ : MulChar F S) (a : F) :
    ∑ b : F, mulCharKloostermanSum ψ χ a b = 0 := by
  have h : (∑ b : F, mulCharKloostermanSum ψ χ a b) =
      ∑ b : F, mulCharKloostermanSum ψ χ⁻¹ b a :=
    Finset.sum_congr rfl fun b _ ↦ mulCharKloostermanSum_comm ψ χ a b
  rw [h, sum_mulCharKloostermanSum_left hψ χ⁻¹ a]

/-- Vanishing left first moment $\sum_{a \in F} K(\psi; a, b) = 0$ over a finite field $F$ for
nontrivial $\psi \ne 1$ valued in an integral domain $S$. -/
theorem sum_kloostermanSum_left {S : Type*} [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (b : F) : ∑ a : F, kloostermanSum ψ a b = 0 := by
  simp_rw [← mulCharKloostermanSum_one]; exact sum_mulCharKloostermanSum_left hψ 1 b

/-- Vanishing right first moment $\sum_{b \in F} K(\psi; a, b) = 0$ over a finite field $F$ for
nontrivial $\psi \ne 1$ valued in an integral domain $S$. -/
theorem sum_kloostermanSum_right {S : Type*} [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (a : F) : ∑ b : F, kloostermanSum ψ a b = 0 := by
  simp_rw [← mulCharKloostermanSum_one]; exact sum_mulCharKloostermanSum_right hψ 1 a

end MomentsAndFourier

/-- Punctured first moment $\sum_{x \in F^\times} K(\psi; a, x) = 1$ for $a \ne 0$ and nontrivial
$\psi \ne 1$ valued in an integral domain $S$. -/
theorem sum_unit_kloostermanSum_right {F S : Type*} [Field F] [Finite F] [Fintype Fˣ]
    [CommRing S] [IsDomain S] {ψ : AddChar F S} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ x : Fˣ, kloostermanSum ψ a (x : F) = 1 := by
  let _ := Fintype.ofFinite F
  have h := Fintype.sum_eq_zero_add_sum_units (fun b : F ↦ kloostermanSum ψ a b)
  rw [sum_kloostermanSum_right hψ a, kloostermanSum_zero_right hψ ha] at h
  exact (eq_neg_of_add_eq_zero_right h.symm).trans (neg_neg 1)

section MomentsAndFourier2

variable {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]

/-- Parseval second moment $\sum_{b \in F} \|K(\psi, \chi; a, b)\|^2 = |F|(|F| - 1)$ for complex
characters on a finite field $F$ with $\psi \ne 1$ (valid unconditionally for all $a \in F$). -/
theorem sum_norm_mulCharKloostermanSum_sq_right {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (χ : MulChar F ℂ) (a : F) :
    ∑ b : F, ‖mulCharKloostermanSum ψ χ a b‖ ^ 2 =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  classical
  have hprim : ψ.IsPrimitive := IsPrimitive.of_ne_one hψ
  suffices hC : (∑ b : F, (‖mulCharKloostermanSum ψ χ a b‖ ^ 2 : ℂ)) =
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) by exact_mod_cast hC
  have hnorm (b : F) : (‖mulCharKloostermanSum ψ χ a b‖ ^ 2 : ℂ) =
      mulCharKloostermanSum ψ χ a b * star (mulCharKloostermanSum ψ χ a b) := by
    rw [RCLike.star_def, Complex.mul_conj']
  simp_rw [hnorm, star_mulCharKloostermanSum, mulCharKloostermanSum_def, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  have hinner (u v : Fˣ) :
      ∑ b : F, (χ (u : F) * ψ (a * (u : F) + b * ↑u⁻¹)) *
          (χ⁻¹ (v : F) * ψ (-a * (v : F) + -b * ↑v⁻¹)) =
        if u = v then (Fintype.card F : ℂ) else 0 := by
    have hrew (b : F) :
        (χ (u : F) * ψ (a * (u : F) + b * ↑u⁻¹)) *
            (χ⁻¹ (v : F) * ψ (-a * (v : F) + -b * ↑v⁻¹)) =
          (χ (u : F) * χ⁻¹ (v : F) * ψ (a * ((u : F) - (v : F)))) *
            ψ (b * (↑u⁻¹ - ↑v⁻¹)) := by
      have hadd : (a * (u : F) + b * ↑u⁻¹) + (-a * (v : F) + -b * ↑v⁻¹) =
          a * ((u : F) - (v : F)) + b * (↑u⁻¹ - ↑v⁻¹) := by ring
      rw [mul_mul_mul_comm, ← ψ.map_add_eq_mul, hadd, ψ.map_add_eq_mul]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [sum_mulShift (R' := ℂ) (ψ := ψ) (↑u⁻¹ - ↑v⁻¹ : F) hprim]
    by_cases huv : u = v
    · subst huv
      simp [MulChar.inv_apply_eq_inv', mul_inv_cancel₀ (u.isUnit.map χ).ne_zero]
    · have hne : (↑u⁻¹ - ↑v⁻¹ : F) ≠ 0 :=
        fun h ↦ huv (inv_injective (Units.ext (sub_eq_zero.mp h)))
      rw [ite_eq_right hne, ite_eq_right huv, Nat.cast_zero, mul_zero]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; ring

/-- Untwisted Parseval second moment $\sum_{b \in F} \|K(\psi; a, b)\|^2 = |F|(|F| - 1)$ for
$\psi \ne 1$. -/
theorem sum_norm_kloostermanSum_sq_right {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) :
    ∑ b : F, ‖kloostermanSum ψ a b‖ ^ 2 =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  simp_rw [← mulCharKloostermanSum_one]; exact sum_norm_mulCharKloostermanSum_sq_right hψ 1 a

/-- Punctured second moment $\sum_{x \in F^\times} \|K(\psi; a, x)\|^2 = |F|^2 - |F| - 1$ for
$a \ne 0$ and $\psi \ne 1$. -/
theorem sum_unit_norm_kloostermanSum_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ x : Fˣ, ‖kloostermanSum ψ a (x : F)‖ ^ 2 =
      (Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) - 1 := by
  have h := Fintype.sum_eq_zero_add_sum_units (fun b : F ↦ ‖kloostermanSum ψ a b‖ ^ 2)
  rw [sum_norm_kloostermanSum_sq_right hψ a, kloostermanSum_zero_right hψ ha] at h
  norm_num at h; linarith

/-- Punctured twisted second moment
$\sum_{x \in F^\times} \|K(\psi, \chi; a, x)\|^2 = |F|(|F| - 2)$ for $a \ne 0$, $\psi \ne 1$, and
$\chi \ne 1$. -/
theorem sum_unit_norm_mulCharKloostermanSum_sq_of_ne_one {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ x : Fˣ, ‖mulCharKloostermanSum ψ χ a (x : F)‖ ^ 2 =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 2) := by
  have h := Fintype.sum_eq_zero_add_sum_units (fun b : F ↦ ‖mulCharKloostermanSum ψ χ a b‖ ^ 2)
  have h0 : ‖mulCharKloostermanSum ψ χ a 0‖ ^ 2 = (Fintype.card F : ℝ) := by
    rw [mulCharKloostermanSum_zero_right ψ χ ha, norm_mul]
    have hu : ‖χ⁻¹ a‖ = 1 := by simpa using χ⁻¹.norm_apply_unit (Units.mk0 a ha)
    rw [hu, one_mul, TauCeti.norm_gaussSum hχ (IsPrimitive.of_ne_one hψ),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sum_norm_mulCharKloostermanSum_sq_right hψ χ a, h0] at h; linarith

/-- Full two-parameter twisted second moment
$\sum_{(a, b) \in F \times F} \|K(\psi, \chi; a, b)\|^2 = |F|^2(|F| - 1)$ for $\psi \ne 1$. -/
theorem sum_prod_norm_mulCharKloostermanSum_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : MulChar F ℂ) :
    ∑ ab : F × F, ‖mulCharKloostermanSum ψ χ ab.1 ab.2‖ ^ 2 =
      (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_norm_mulCharKloostermanSum_sq_right hψ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Full two-parameter untwisted second moment
$\sum_{(a, b) \in F \times F} \|K(\psi; a, b)\|^2 = |F|^2(|F| - 1) = |F|^3 - |F|^2$ for
$\psi \ne 1$. -/
theorem sum_prod_norm_kloostermanSum_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ ab : F × F, ‖kloostermanSum ψ ab.1 ab.2‖ ^ 2 =
      (Fintype.card F : ℝ) ^ 3 - (Fintype.card F : ℝ) ^ 2 := by
  simp_rw [← mulCharKloostermanSum_one, sum_prod_norm_mulCharKloostermanSum_sq hψ 1]; ring

/-- Non-degenerate unit-pair untwisted second moment
$\sum_{(u, v) \in F^\times \times F^\times} \|K(\psi; u, v)\|^2 = (|F| - 1)(|F|^2 - |F| - 1)$
for $\psi \ne 1$. -/
theorem sum_prod_units_norm_kloostermanSum_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ uv : Fˣ × Fˣ, ‖kloostermanSum ψ (uv.1 : F) (uv.2 : F)‖ ^ 2 =
      ((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) - 1) := by
  rw [Fintype.sum_prod_type]
  have hrow (u : Fˣ) :
      ∑ v : Fˣ, ‖kloostermanSum ψ (u : F) (v : F)‖ ^ 2 =
        (Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) - 1 :=
    sum_unit_norm_kloostermanSum_sq hψ u.ne_zero
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; ring

/-- Non-degenerate unit-pair twisted second moment
$\sum_{(u, v) \in F^\times \times F^\times} \|K(\psi, \chi; u, v)\|^2 = |F|(|F| - 1)(|F| - 2)$
for $\psi \ne 1$ and $\chi \ne 1$. -/
theorem sum_prod_units_norm_mulCharKloostermanSum_sq_of_ne_one {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ∑ uv : Fˣ × Fˣ, ‖mulCharKloostermanSum ψ χ (uv.1 : F) (uv.2 : F)‖ ^ 2 =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) - 2) := by
  rw [Fintype.sum_prod_type]
  have hrow (u : Fˣ) :
      ∑ v : Fˣ, ‖mulCharKloostermanSum ψ χ (u : F) (v : F)‖ ^ 2 =
        (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 2) :=
    sum_unit_norm_mulCharKloostermanSum_sq_of_ne_one hψ hχ u.ne_zero
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; ring

/-- Punctured-plane untwisted second moment
$\sum_{(a, b) \ne (0, 0)} \|K(\psi; a, b)\|^2 = |F|^3 - 2|F|^2 + 2|F| - 1$ for $\psi \ne 1$. -/
theorem sum_prod_ne_zero_norm_kloostermanSum_sq [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ ab ∈ Finset.univ.filter (· ≠ ((0, 0) : F × F)), ‖kloostermanSum ψ ab.1 ab.2‖ ^ 2 =
      (Fintype.card F : ℝ) ^ 3 - 2 * (Fintype.card F : ℝ) ^ 2 + 2 * (Fintype.card F : ℝ) - 1 := by
  have hall := sum_prod_norm_kloostermanSum_sq hψ
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun ab : F × F ↦ ‖kloostermanSum ψ ab.1 ab.2‖ ^ 2) (Finset.mem_univ (0, 0))
  have herase : Finset.univ.erase ((0, 0) : F × F) =
      Finset.univ.filter (· ≠ ((0, 0) : F × F)) := by
    ext ab; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  rw [herase] at hsplit
  have h00 : ‖kloostermanSum ψ (0 : F) 0‖ ^ 2 = ((Fintype.card F : ℝ) - 1) ^ 2 := by
    rw [kloostermanSum_zero_zero, norm_natCast, ← Nat.card_eq_fintype_card, Nat.card_units,
      Nat.card_eq_fintype_card, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  dsimp only at hsplit
  rw [h00, hall] at hsplit
  linarith

/-- Punctured-plane twisted second moment
$\sum_{(a, b) \ne (0, 0)} \|K(\psi, \chi; a, b)\|^2 = |F|^3 - |F|^2$ for $\psi \ne 1$ and
$\chi \ne 1$. -/
theorem sum_prod_ne_zero_norm_mulCharKloostermanSum_sq_of_ne_one [DecidableEq F] {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ∑ ab ∈ Finset.univ.filter (· ≠ ((0, 0) : F × F)), ‖mulCharKloostermanSum ψ χ ab.1 ab.2‖ ^ 2 =
      (Fintype.card F : ℝ) ^ 3 - (Fintype.card F : ℝ) ^ 2 := by
  have hall := sum_prod_norm_mulCharKloostermanSum_sq hψ χ
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun ab : F × F ↦ ‖mulCharKloostermanSum ψ χ ab.1 ab.2‖ ^ 2) (Finset.mem_univ (0, 0))
  have herase : Finset.univ.erase ((0, 0) : F × F) =
      Finset.univ.filter (· ≠ ((0, 0) : F × F)) := by
    ext ab; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  rw [herase] at hsplit
  dsimp only at hsplit
  rw [mulCharKloostermanSum_zero_zero_of_ne_one ψ hχ, norm_zero, sq, zero_mul, zero_add,
    hall] at hsplit
  linarith

/-- **Multiplicative Mellin transform of `AddChar.kloostermanSum`**: over a finite field $F$,
$\sum_{x \in F^\times} \chi(x)\,K(\psi; 1, x) = g(\chi, \psi)^2$ in any commutative ring $S$. -/
theorem sum_unit_mulChar_mul_kloostermanSum_eq_gaussSum_sq {S : Type*} [CommRing S]
    (ψ : AddChar F S) (χ : MulChar F S) :
    ∑ x : Fˣ, χ (x : F) * kloostermanSum ψ 1 (x : F) = gaussSum χ ψ ^ 2 := by
  simp_rw [kloostermanSum_def, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm, sq, gaussSum_eq_sum_units χ ψ, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w ↦ ?_).symm
  change (χ (u : F) * ψ (u : F)) * (χ (w : F) * ψ (w : F)) =
    χ ((u * w : Fˣ) : F) * ψ ((u : F) + ((u * w : Fˣ) : F) * ↑u⁻¹)
  have hc : ((u * w : Fˣ) : F) * ↑u⁻¹ = (w : F) := by
    rw [Units.val_mul, mul_comm (u : F) (w : F), mul_assoc, Units.mul_inv, mul_one]
  rw [hc, Units.val_mul, map_mul, ψ.map_add_eq_mul]; ring

/-- **Multiplicative Fourier / Gauss-sum convolution identity**: for $a, b \ne 0$ in a finite field
$F$ and any complex additive character $\psi$,
$(|F| - 1)\,K(\psi; a, b) = \sum_{\chi} \chi^{-1}(a b)\,g(\chi, \psi)^2$. -/
theorem card_sub_one_mul_kloostermanSum_eq_sum_gaussSum_sq (ψ : AddChar F ℂ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ((Fintype.card F : ℂ) - 1) * kloostermanSum ψ a b =
      ∑ χ : MulChar F ℂ, χ⁻¹ (a * b) * gaussSum χ ψ ^ 2 := by
  classical
  have hexp : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hexpC : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  let w : Fˣ := Units.mk0 (a * b) (mul_ne_zero ha hb)
  simp_rw [← sum_unit_mulChar_mul_kloostermanSum_eq_gaussSum_sq ψ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have horth (x : Fˣ) :
      ∑ χ : MulChar F ℂ, χ⁻¹ (a * b) * (χ (x : F) * kloostermanSum ψ 1 (x : F)) =
        if x = w then ((Fintype.card F : ℂ) - 1) * kloostermanSum ψ 1 (x : F) else 0 := by
    have hterm (χ : MulChar F ℂ) :
        χ⁻¹ (a * b) * (χ (x : F) * kloostermanSum ψ 1 (x : F)) =
          ((((MulChar.mulEquivToUnitHom χ w)⁻¹ : ℂˣ) : ℂ) *
            (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ))) * kloostermanSum ψ 1 (x : F) := by
      have hw : a * b = (w : F) := rfl
      rw [hw, MulChar.inv_apply_eq_inv']
      simp [MulChar.mulEquivToUnitHom_apply, MulChar.coe_equivToUnitHom, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum_char : (∑ χ : MulChar F ℂ, ((((MulChar.mulEquivToUnitHom χ w)⁻¹ : ℂˣ) : ℂ) *
          (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ)))) =
        ∑ φ : Fˣ →* ℂˣ, (((φ w)⁻¹ : ℂˣ) : ℂ) * ((φ x : ℂˣ) : ℂ) :=
      Fintype.sum_equiv MulChar.mulEquivToUnitHom.toEquiv _ _ fun _ ↦ rfl
    rw [hsum_char, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite]
    split_ifs with hxw
    · rw [Nat.card_units, Nat.card_eq_fintype_card]
      have hge : 1 ≤ Fintype.card F := Fintype.card_pos; push_cast [hge]; rfl
    · exact zero_mul _
  simp_rw [horth]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have ha_unit : a = ((Units.mk0 a ha : Fˣ) : F) := rfl
  have hw_coe : (w : F) = ((Units.mk0 a ha : Fˣ) : F) * b := rfl
  rw [hw_coe, ← kloostermanSum_unit_left, ← ha_unit]

end MomentsAndFourier2

/-! ### 4. Concrete `[Nontrivial]` witnesses over `ZMod p` and `ZMod 5` -/

section Witnesses

/-- Concrete evaluation $K(\psi_p; 0, 0) = p - 1$ on the prime finite field `ZMod p`. -/
theorem kloostermanSum_stdAddChar_zmod_p_zero_zero (p : ℕ) [Fact p.Prime] :
    kloostermanSum (ZMod.stdAddChar (N := p)) (0 : ZMod p) 0 = (p : ℂ) - 1 := by
  rw [kloostermanSum_zero_zero_field, ZMod.card]

/-- Concrete evaluation $K(\psi_p; 1, 0) = -1$ on the prime finite field `ZMod p`. -/
theorem kloostermanSum_stdAddChar_zmod_p_one_zero (p : ℕ) [Fact p.Prime] :
    kloostermanSum (ZMod.stdAddChar (N := p)) (1 : ZMod p) 0 = -1 :=
  kloostermanSum_zero_right (IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p)) one_ne_zero

/-- Active non-degenerate witness on `ZMod 5`: there exists $u \in (\mathrm{ZMod}\,5)^\times$ with
$K(\psi_5; 1, u) \ne 0$. -/
theorem exists_zmod_five_kloostermanSum_ne_zero :
    ∃ u : (ZMod 5)ˣ, kloostermanSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) (u : ZMod 5) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra h; push Not at h
  have hsum := sum_unit_kloostermanSum_right
    (IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 5)) (one_ne_zero : (1 : ZMod 5) ≠ 0)
  simp [h] at hsum

private lemma exists_zmod_prime_salieSum_eq_and_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (salieSum (ZMod.stdAddChar (N := p)) (0 : ZMod p) 0 = 0) ∧
      ∃ b : ZMod p, salieSum (ZMod.stdAddChar (N := p)) (1 : ZMod p) b ≠ 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hq_ne : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  refine ⟨by rw [salieSum_def]; exact mulCharKloostermanSum_zero_zero_of_ne_one _ hq_ne, ?_⟩
  by_contra h; push Not at h
  have hnorm := sum_norm_mulCharKloostermanSum_sq_right
    (IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p))
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) (1 : ZMod p)
  simp_rw [← salieSum_def, h, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
    ZMod.card] at hnorm
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  nlinarith

/-- Active non-degenerate witness on `ZMod 5` exhibiting both vanishing and non-vanishing values of
`AddChar.salieSum` alongside nontriviality of `ZMod 5`. -/
theorem exists_zmod_five_salieSum_eq_and_ne_zero :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        salieSum (ZMod.stdAddChar (N := 5)) (0 : ZMod 5) 0 = 0 ∧
        ∃ b : ZMod 5, salieSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) b ≠ 0 := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨hp, inferInstance, exists_zmod_prime_salieSum_eq_and_ne_zero (by decide)⟩

end Witnesses

end AddChar
