module

public import PaperLib.NumberTheory.Cyclotomic.QCongruence.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial and Fraction-Field Modular Congruences

Foundational reduced-fraction extensions, quotient-ring residue homomorphisms, and general unique
factorization domain fraction-field modular congruence theory building on
`PaperLib.NumberTheory.Cyclotomic.QCongruence.Basic`:

1. **PID reduced-fraction characterizations, Chinese remainder combination, and residue map
   (`RatFunc.isQLocalAt_iff_isCoprime_denom`, `RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num`,
   `RatFunc.modResidue`)**:
   connects `PaperLib.RatFunc.IsQLocalAt` and `PaperLib.RatFunc.QModEq` over `[Field F]` to
   reduced monic denominators `f.denom` and reduced numerators `f.num`, establishes Chinese
   remainder and LCM modulus combination (`RatFunc.QModEq.mul_left_of_isCoprime`,
   `RatFunc.qModEq_prod_of_pairwise_isCoprime`, `RatFunc.QModEq.mul_pow_of_isCoprime`), and
   defines the quotient-ring homomorphism `RatFunc.modResidue` into
   `Polynomial F ⧸ Ideal.span {P}` (`RatFunc.qModEq_iff_modResidue_eq`).
2. **Unique factorization domain fraction-field congruence and specialization
   (`IsFractionRing.IsModIntegral`, `IsFractionRing.ModEq`, `IsFractionRing.ModEq.map_div`)**:
   formulates $m$-integrality and congruence modulo $m \in R$ in any fraction field $K$ over $R$,
   proves reduced-fraction characterization, ring congruence laws, Chinese remainder theorem
   (`IsFractionRing.ModEq.mul_of_isRelPrime`), exact bridges to
   `PaperLib.RatFunc.IsQLocalAt` / `PaperLib.RatFunc.QModEq` over `Polynomial R`
   (`IsFractionRing.isQLocalAt_polynomial_iff`, `IsFractionRing.modEq_polynomial_iff_qModEq`) and
   to `Rat.IsModIntegral` / `Rat.QModEq` over `ℤ` (`IsFractionRing.isModIntegral_int_iff`,
   `IsFractionRing.isModIntegral_int_natCast_iff`, `IsFractionRing.modEq_int_iff`,
   `IsFractionRing.modEq_int_natCast_iff`), and specialization of fraction congruences along ring
   homomorphisms $\varphi : R \to S$ (`IsFractionRing.ModEq.map_div`).

## Main declarations

* `RatFunc.isQLocalAt_iff_isCoprime_denom`, `RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num`
* `RatFunc.modResidue`, `RatFunc.qModEq_iff_modResidue_eq`
* `RatFunc.QModEq.mul_left_of_isCoprime`, `RatFunc.qModEq_prod_of_pairwise_isCoprime`,
  `RatFunc.QModEq.mul_pow_of_isCoprime`
* `IsFractionRing.IsModIntegral`, `IsFractionRing.ModEq`,
  `IsFractionRing.ModEq.mul_of_isRelPrime`
* `IsFractionRing.isQLocalAt_polynomial_iff`, `IsFractionRing.modEq_polynomial_iff_qModEq`
* `IsFractionRing.isModIntegral_int_iff`, `IsFractionRing.isModIntegral_int_natCast_iff`,
  `IsFractionRing.modEq_int_iff`, `IsFractionRing.modEq_int_natCast_iff`
* `IsFractionRing.ModEq.map_div`, `IsFractionRing.ModEq.map_div_of_isRelPrime_mul`

## References

* Xiaoxia Wang, Chang Xu, *$q$-Supercongruences on triple and quadruple sums*, arXiv:2202.06269
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace RatFunc

open PaperLib.RatFunc

section UFD

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- If $f \equiv g \pmod{P}$ and $g$ is $P$-local, then $f$ is $P$-local. -/
theorem QModEq.isQLocalAt_left {P : Polynomial R} {f g : RatFunc R}
    (h : QModEq P f g) (hg : IsQLocalAt P g) : IsQLocalAt P f := by
  simpa only [sub_add_cancel] using h.isQLocalAt.add hg

end UFD

section Field

variable {F : Type*} [Field F]

/-! ### Reduced-Fraction Characterizations and Coprime CRT in `RatFunc F` -/

/-- Denominator-clearing criterion in `RatFunc F`: if $f = a / b$ with $b \ne 0$ and $b$ coprime to
$P$, then `f` is $P$-local and divisibility $P \mid a$ transfers to $P \mid f.\mathrm{num}$. -/
theorem isQLocalAt_and_dvd_num_of_eq_div {P a b : Polynomial F} {f : RatFunc F}
    (hb0 : b ≠ 0) (hbP : IsCoprime b P)
    (hf : f = algebraMap (Polynomial F) (RatFunc F) a / algebraMap (Polynomial F) (RatFunc F) b) :
    IsQLocalAt P f ∧ (P ∣ a → P ∣ f.num) := by
  have hDenCop : IsCoprime f.denom P :=
    hbP.of_isCoprime_of_dvd_left ((denom_dvd hb0).mpr ⟨a, hf⟩)
  refine ⟨⟨f.num, f.denom, f.denom_ne_zero, (num_div_denom f).symm,
      isRelPrime_iff_isCoprime.mpr hDenCop⟩, fun hPa ↦ ?_⟩
  have hCross : f.num * b = a * f.denom := (num_mul_eq_mul_denom_iff hb0).mpr hf
  exact hbP.symm.dvd_of_dvd_mul_right (hCross ▸ dvd_mul_of_dvd_left hPa f.denom)

/-- Over a field `F`, a rational function $f \in F(X)$ is $P$-local if and only if its reduced
monic denominator `f.denom` is coprime to $P$ in $F[X]$. -/
theorem isQLocalAt_iff_isCoprime_denom {P : Polynomial F} {f : RatFunc F} :
    IsQLocalAt P f ↔ IsCoprime f.denom P :=
  ⟨fun ⟨a, _, hb0, hf, hbP⟩ ↦
      (isRelPrime_iff_isCoprime.mp hbP).of_isCoprime_of_dvd_left ((denom_dvd hb0).mpr ⟨a, hf⟩),
    fun hf ↦
      ⟨f.num, f.denom, f.denom_ne_zero, (num_div_denom f).symm, isRelPrime_iff_isCoprime.mpr hf⟩⟩

/-- Over a field `F`, two rational functions $f, g \in F(X)$ are congruent modulo $P \in F[X]$ if
and only if $(f - g).\mathrm{denom}$ is coprime to $P$ and $P$ divides $(f - g).\mathrm{num}$. -/
theorem qModEq_iff_isCoprime_denom_and_dvd_num {P : Polynomial F} {f g : RatFunc F} :
    QModEq P f g ↔ IsCoprime (f - g).denom P ∧ P ∣ (f - g).num := by
  constructor
  · rintro ⟨a, b, hb0, hfg, hPa, hbP⟩
    have hPair := isQLocalAt_and_dvd_num_of_eq_div hb0 (isRelPrime_iff_isCoprime.mp hbP) hfg
    exact ⟨isQLocalAt_iff_isCoprime_denom.mp hPair.1, hPair.2 hPa⟩
  · rintro ⟨hCop, c, hc⟩
    exact ⟨P * c, (f - g).denom, (f - g).denom_ne_zero,
      by rw [← hc, num_div_denom], ⟨c, rfl⟩, isRelPrime_iff_isCoprime.mpr hCop⟩

/-- Every scalar constant `RatFunc.C c` is $P$-local. -/
theorem isQLocalAt_C (P : Polynomial F) (c : F) : IsQLocalAt P (RatFunc.C c) := by
  simpa [RatFunc.algebraMap_C] using isQLocalAt_algebraMap P (Polynomial.C c)

/-- The indeterminate `RatFunc.X` is $P$-local for every modulus $P$. -/
theorem isQLocalAt_X (P : Polynomial F) : IsQLocalAt P (RatFunc.X : RatFunc F) := by
  simpa [RatFunc.algebraMap_X] using
    (isQLocalAt_algebraMap P (Polynomial.X : Polynomial F))

/-- A quotient of polynomials $a / b$ with $b \ne 0$ and $\gcd(b, P) = 1$ is $P$-local. -/
theorem IsQLocalAt.div_of_isCoprime {P a b : Polynomial F}
    (hb0 : b ≠ 0) (hbP : IsCoprime b P) :
    IsQLocalAt P
      (algebraMap (Polynomial F) (RatFunc F) a / algebraMap (Polynomial F) (RatFunc F) b) :=
  (isQLocalAt_and_dvd_num_of_eq_div hb0 hbP rfl).1

/-- If `f.num` is nonzero and coprime to $P$, then $f^{-1}$ is $P$-local. -/
theorem IsQLocalAt.inv {P : Polynomial F} {f : RatFunc F}
    (hf0 : f.num ≠ 0) (hfP : IsCoprime f.num P) :
    IsQLocalAt P f⁻¹ :=
  let _ := hf0
  isQLocalAt_iff_isCoprime_denom.mpr (hfP.of_isCoprime_of_dvd_left (denom_inv_dvd f))

/-- Chinese remainder theorem for coprime polynomial moduli in `RatFunc F`: if $\gcd(P_1, P_2) = 1$,
then congruences modulo $P_1$ and modulo $P_2$ combine to modulus $P_1 P_2$. -/
theorem QModEq.mul_left_of_isCoprime {P₁ P₂ : Polynomial F} {f g : RatFunc F}
    (hCop : IsCoprime P₁ P₂) (h₁ : QModEq P₁ f g) (h₂ : QModEq P₂ f g) :
    QModEq (P₁ * P₂) f g := by
  rw [qModEq_iff_isCoprime_denom_and_dvd_num] at h₁ h₂ ⊢
  exact ⟨h₁.1.mul_right h₂.1, hCop.mul_dvd h₁.2 h₂.2⟩

/-- Pairwise Chinese remainder theorem for finite families of pairwise coprime polynomial moduli in
`RatFunc F`. -/
theorem qModEq_prod_of_pairwise_isCoprime {ι : Type*} (s : Finset ι) (P : ι → Polynomial F)
    {f g : RatFunc F}
    (hPair : (s : Set ι).Pairwise fun i j ↦ IsCoprime (P i) (P j))
    (hMod : ∀ i ∈ s, QModEq (P i) f g) :
    QModEq (∏ i ∈ s, P i) f g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, qModEq_iff_isCoprime_denom_and_dvd_num]
    exact ⟨isCoprime_one_right, one_dvd _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hCopProd : IsCoprime (P a) (∏ i ∈ s, P i) :=
      IsCoprime.prod_right fun i hi ↦
        hPair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact ha hi)
    exact QModEq.mul_left_of_isCoprime hCopProd (hMod a (Finset.mem_insert_self a s))
      (ih (hPair.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
        fun i hi ↦ hMod i (Finset.mem_insert_of_mem hi))

/-- Least-common-multiple modulus combination in `RatFunc F`: if $\gcd(Q, C) = 1$, then congruences
modulo $Q C$ and modulo $C^{k+1}$ combine to modulus $Q C^{k+1}$. -/
theorem QModEq.mul_pow_of_isCoprime {Q C : Polynomial F} {k : ℕ} {f g : RatFunc F}
    (hQC : IsCoprime Q C) (h₁ : QModEq (Q * C) f g) (h₂ : QModEq (C ^ (k + 1)) f g) :
    QModEq (Q * C ^ (k + 1)) f g :=
  QModEq.mul_left_of_isCoprime hQC.pow_right (h₁.of_dvd (dvd_mul_right Q C)) h₂

/-! ### Canonical Quotient-Ring Residue Map `RatFunc.modResidue` -/

/-- Canonical residue map from `RatFunc F` to `Polynomial F ⧸ Ideal.span {P}`, sending a reduced
rational function `f` to $\overline{\mathrm{num}(f)} \cdot \overline{\mathrm{denom}(f)}^{-1}$ via
`Ring.inverse`. -/
@[expose]
noncomputable def modResidue (P : Polynomial F) (f : RatFunc F) :
    Polynomial F ⧸ Ideal.span {P} :=
  Ideal.Quotient.mk (Ideal.span {P}) f.num *
    Ring.inverse (Ideal.Quotient.mk (Ideal.span {P}) f.denom)

/-- Definitional unfolding of `RatFunc.modResidue`. -/
theorem modResidue_def (P : Polynomial F) (f : RatFunc F) :
    modResidue P f =
      Ideal.Quotient.mk (Ideal.span {P}) f.num *
        Ring.inverse (Ideal.Quotient.mk (Ideal.span {P}) f.denom) :=
  rfl

private lemma isUnit_quotient_mk_of_isCoprime {P b : Polynomial F} (hbP : IsCoprime b P) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {P}) b) := by
  obtain ⟨u, v, huv⟩ := hbP
  set π := Ideal.Quotient.mk (Ideal.span {P})
  have hP0 : π P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self P)
  exact IsUnit.of_mul_eq_one_right (π u) (by simpa [map_add, map_mul, hP0] using congrArg π huv)

/-- Evaluating `modResidue P` on a polynomial fraction $a / b$ with $b \ne 0$ and $\gcd(b, P) = 1$
gives $\overline{a} \cdot \overline{b}^{-1}$ in $F[X] / (P)$. -/
theorem modResidue_div_algebraMap {P a b : Polynomial F}
    (hb0 : b ≠ 0) (hbP : IsCoprime b P) :
    modResidue P
        (algebraMap (Polynomial F) (RatFunc F) a / algebraMap (Polynomial F) (RatFunc F) b) =
      Ideal.Quotient.mk (Ideal.span {P}) a *
        Ring.inverse (Ideal.Quotient.mk (Ideal.span {P}) b) := by
  set f := algebraMap (Polynomial F) (RatFunc F) a / algebraMap (Polynomial F) (RatFunc F) b
  set π := Ideal.Quotient.mk (Ideal.span {P})
  have ub : IsUnit (π b) := isUnit_quotient_mk_of_isCoprime hbP
  have ud : IsUnit (π f.denom) :=
    isUnit_quotient_mk_of_isCoprime
      (isQLocalAt_iff_isCoprime_denom.mp (isQLocalAt_and_dvd_num_of_eq_div hb0 hbP rfl).1)
  have hCross : π f.num * π b = π a * π f.denom := by
    have hPoly : f.num * b = a * f.denom := (num_mul_eq_mul_denom_iff hb0).mpr rfl
    simpa only [map_mul] using congrArg π hPoly
  rw [modResidue_def, Ring.eq_mul_inverse_iff_mul_eq _ _ _ ub]
  calc π f.num * Ring.inverse (π f.denom) * π b
      = π f.num * π b * Ring.inverse (π f.denom) := by ring
    _ = π a * (π f.denom * Ring.inverse (π f.denom)) := by rw [hCross, mul_assoc]
    _ = π a := by rw [Ring.mul_inverse_cancel _ ud, mul_one]

@[simp, grind =]
theorem modResidue_algebraMap (P a : Polynomial F) :
    modResidue P (algebraMap (Polynomial F) (RatFunc F) a) =
      Ideal.Quotient.mk (Ideal.span {P}) a := by
  simp [modResidue]

@[simp, grind =]
theorem modResidue_zero (P : Polynomial F) : modResidue P (0 : RatFunc F) = 0 := by
  simp [modResidue]

@[simp, grind =]
theorem modResidue_one (P : Polynomial F) : modResidue P (1 : RatFunc F) = 1 := by
  simp [modResidue]

/-- `RatFunc.modResidue P` commutes with negation on $P$-local rational functions. -/
theorem modResidue_neg {P : Polynomial F} {f : RatFunc F} (hf : IsQLocalAt P f) :
    modResidue P (-f) = -modResidue P f := by
  have hfDen : IsCoprime f.denom P := isQLocalAt_iff_isCoprime_denom.mp hf
  rw [show -f = algebraMap (Polynomial F) (RatFunc F) (-f.num) /
      algebraMap (Polynomial F) (RatFunc F) f.denom by rw [map_neg, neg_div, num_div_denom],
    modResidue_div_algebraMap f.denom_ne_zero hfDen, map_neg, modResidue_def]
  ring

/-- `RatFunc.modResidue P` preserves addition on $P$-local rational functions. -/
theorem modResidue_add {P : Polynomial F} {f g : RatFunc F}
    (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    modResidue P (f + g) = modResidue P f + modResidue P g := by
  have hfDen : IsCoprime f.denom P := isQLocalAt_iff_isCoprime_denom.mp hf
  have hgDen : IsCoprime g.denom P := isQLocalAt_iff_isCoprime_denom.mp hg
  set π := Ideal.Quotient.mk (Ideal.span {P})
  have uf : IsUnit (π f.denom) := isUnit_quotient_mk_of_isCoprime hfDen
  have ug : IsUnit (π g.denom) := isUnit_quotient_mk_of_isCoprime hgDen
  have hEq : f + g =
      algebraMap (Polynomial F) (RatFunc F) (f.num * g.denom + f.denom * g.num) /
        algebraMap (Polynomial F) (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← num_div_denom f, ← num_div_denom g]
    rw [div_add_div _ _ (algebraMap_ne_zero f.denom_ne_zero) (algebraMap_ne_zero g.denom_ne_zero),
      ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [hEq,
    modResidue_div_algebraMap (mul_ne_zero f.denom_ne_zero g.denom_ne_zero) (hfDen.mul_left hgDen),
    map_add, map_mul, map_mul, map_mul, Ring.inverse_mul (Or.inl uf)]
  calc (π f.num * π g.denom + π f.denom * π g.num) *
        (Ring.inverse (π g.denom) * Ring.inverse (π f.denom))
      = π f.num * (π g.denom * Ring.inverse (π g.denom)) * Ring.inverse (π f.denom) +
        π g.num * Ring.inverse (π g.denom) * (π f.denom * Ring.inverse (π f.denom)) := by ring
    _ = modResidue P f + modResidue P g := by
        rw [Ring.mul_inverse_cancel _ ug, Ring.mul_inverse_cancel _ uf, mul_one, mul_one,
          modResidue_def, modResidue_def]

/-- `RatFunc.modResidue P` preserves subtraction on $P$-local rational functions. -/
theorem modResidue_sub {P : Polynomial F} {f g : RatFunc F}
    (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    modResidue P (f - g) = modResidue P f - modResidue P g := by
  rw [sub_eq_add_neg, modResidue_add hf hg.neg, modResidue_neg hg, sub_eq_add_neg]

/-- `RatFunc.modResidue P` preserves multiplication on $P$-local rational functions. -/
theorem modResidue_mul {P : Polynomial F} {f g : RatFunc F}
    (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    modResidue P (f * g) = modResidue P f * modResidue P g := by
  have hfDen : IsCoprime f.denom P := isQLocalAt_iff_isCoprime_denom.mp hf
  have hgDen : IsCoprime g.denom P := isQLocalAt_iff_isCoprime_denom.mp hg
  set π := Ideal.Quotient.mk (Ideal.span {P})
  have uf : IsUnit (π f.denom) := isUnit_quotient_mk_of_isCoprime hfDen
  have hEq : f * g =
      algebraMap (Polynomial F) (RatFunc F) (f.num * g.num) /
        algebraMap (Polynomial F) (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← num_div_denom f, ← num_div_denom g]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  rw [hEq,
    modResidue_div_algebraMap (mul_ne_zero f.denom_ne_zero g.denom_ne_zero) (hfDen.mul_left hgDen),
    map_mul, map_mul, Ring.inverse_mul (Or.inl uf), modResidue_def, modResidue_def]
  ring

/-- `RatFunc.modResidue P` preserves natural powers on $P$-local rational functions. -/
theorem modResidue_pow {P : Polynomial F} {f : RatFunc F} (hf : IsQLocalAt P f) (n : ℕ) :
    modResidue P (f ^ n) = modResidue P f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, modResidue_mul (hf.pow n) hf, ih]

/-- `RatFunc.modResidue P` preserves finite sums of $P$-local rational functions. -/
theorem modResidue_sum {ι : Type*} {P : Polynomial F} (s : Finset ι) (f : ι → RatFunc F)
    (hf : ∀ i ∈ s, IsQLocalAt P (f i)) :
    modResidue P (∑ i ∈ s, f i) = ∑ i ∈ s, modResidue P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      modResidue_add (hf a (Finset.mem_insert_self a s))
        (IsQLocalAt.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `RatFunc.modResidue P` preserves finite products of $P$-local rational functions. -/
theorem modResidue_prod {ι : Type*} {P : Polynomial F} (s : Finset ι) (f : ι → RatFunc F)
    (hf : ∀ i ∈ s, IsQLocalAt P (f i)) :
    modResidue P (∏ i ∈ s, f i) = ∏ i ∈ s, modResidue P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      modResidue_mul (hf a (Finset.mem_insert_self a s))
        (IsQLocalAt.prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Two $P$-local rational functions are congruent modulo $P$ if and only if their residues in
`Polynomial F ⧸ Ideal.span {P}` coincide. -/
theorem qModEq_iff_modResidue_eq {P : Polynomial F} {f g : RatFunc F}
    (hf : IsQLocalAt P f) (hg : IsQLocalAt P g) :
    QModEq P f g ↔ modResidue P f = modResidue P g := by
  have hSub : IsCoprime (f - g).denom P := isQLocalAt_iff_isCoprime_denom.mp (hf.sub hg)
  have uInv : IsUnit (Ring.inverse (Ideal.Quotient.mk (Ideal.span {P}) (f - g).denom)) :=
    (isUnit_quotient_mk_of_isCoprime hSub).ringInverse
  rw [qModEq_iff_isCoprime_denom_and_dvd_num, and_iff_right hSub, ← sub_eq_zero,
    ← modResidue_sub hf hg, modResidue_def, uInv.mul_left_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end Field

/-! ### Concrete Non-Vacuity Benchmark over `RatFunc ℚ` -/

/-- Non-vacuity benchmark on `RatFunc ℚ`: with non-constant modulus
$P = (X - 1)^2 \in \mathbb{Q}[X]$ and genuine rational functions of degree $\ge 1$, exhibits both
$(X - 1)^2$-local and non-$(X - 1)^2$-local elements together with distinct functions congruent
modulo $(X - 1)^2$ and functions congruent modulo $X - 1$ yet incongruent modulo $(X - 1)^2$. -/
theorem exists_ratFunc_qModEq_and_not_qModEq_benchmark :
    let P : Polynomial ℚ := (Polynomial.X - 1) ^ 2
    let f₁ : RatFunc ℚ := (RatFunc.X ^ 2) / (RatFunc.X + 1)
    let f₂ : RatFunc ℚ := (2 * RatFunc.X - 1) / (RatFunc.X + 1)
    let h : RatFunc ℚ := RatFunc.X / (RatFunc.X + 1)
    IsQLocalAt P f₁ ∧
      ¬ IsQLocalAt P ((1 : RatFunc ℚ) / (RatFunc.X - 1)) ∧
      f₁ ≠ f₂ ∧ QModEq P f₁ f₂ ∧
      QModEq (Polynomial.X - 1) f₁ h ∧ ¬ QModEq P f₁ h := by
  intro P f₁ f₂ h
  have hLin1 : Polynomial.X + (1 : Polynomial ℚ) ≠ 0 := (Polynomial.monic_X_add_C 1).ne_zero
  have hLinm1 : Polynomial.X - (1 : Polynomial ℚ) ≠ 0 := (Polynomial.monic_X_sub_C 1).ne_zero
  have hCopBase : IsCoprime (Polynomial.X + (1 : Polynomial ℚ)) (Polynomial.X - 1) :=
    ⟨Polynomial.C (1 / 2 : ℚ), Polynomial.C (-1 / 2 : ℚ), by
      ext n; rcases n with _ | _ | n <;> simp [Polynomial.coeff_one] <;> ring⟩
  have hCopP : IsCoprime (Polynomial.X + (1 : Polynomial ℚ)) P := hCopBase.pow_right
  have hf₁Eq : f₁ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) := by simp [f₁]
  have hf₂Eq : f₂ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (2 * Polynomial.X - 1) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) := by simp [f₂, map_ofNat]
  have hhEq : h = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) := by simp [h]
  refine ⟨hf₁Eq ▸ IsQLocalAt.div_of_isCoprime hLin1 hCopP, ?_, ?_, ?_, ?_, ?_⟩
  · intro hBad
    set z : RatFunc ℚ := (1 : RatFunc ℚ) / (RatFunc.X - 1)
    have hz : z = algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X - 1) := by simp [z]
    have hMon : (Polynomial.X - (1 : Polynomial ℚ)).Monic := Polynomial.monic_X_sub_C 1
    have hCross : z.num * (Polynomial.X - 1) = 1 * z.denom :=
      (num_mul_eq_mul_denom_iff hMon.ne_zero).mpr hz
    have hDenEq : z.denom = Polynomial.X - 1 :=
      Polynomial.eq_of_monic_of_associated (monic_denom z) hMon
        (associated_of_dvd_dvd ((denom_dvd hMon.ne_zero).mpr ⟨1, hz⟩)
          ⟨z.num, by rw [one_mul] at hCross; rw [← hCross, mul_comm]⟩)
    have hCop : IsCoprime (Polynomial.X - (1 : Polynomial ℚ)) P :=
      hDenEq ▸ isQLocalAt_iff_isCoprime_denom.mp hBad
    exact Polynomial.not_isUnit_X_sub_C (1 : ℚ)
      (hCop.isUnit_of_dvd' dvd_rfl (dvd_pow_self (Polynomial.X - 1) (by decide)))
  · intro hEq
    have hDiff0 : f₁ - f₂ = 0 := sub_eq_zero.mpr hEq
    rw [hf₁Eq, hf₂Eq, div_sub_div_same, div_eq_zero_iff] at hDiff0
    rcases hDiff0 with hNum0 | hDen0
    · rw [← map_sub] at hNum0
      have hEval := congrArg (Polynomial.eval 0)
        ((map_eq_zero_iff _ (algebraMap_injective ℚ)).mp hNum0)
      simp at hEval
    · exact algebraMap_ne_zero hLin1 hDen0
  · refine ⟨P, Polynomial.X + 1, hLin1, ?_, dvd_rfl, isRelPrime_iff_isCoprime.mpr hCopP⟩
    rw [hf₁Eq, hf₂Eq, div_sub_div_same, ← map_sub]
    congr 2; dsimp only [P]; ring
  · refine ⟨(Polynomial.X - 1) * Polynomial.X, Polynomial.X + 1, hLin1, ?_,
      dvd_mul_right _ _, isRelPrime_iff_isCoprime.mpr hCopBase⟩
    rw [hf₁Eq, hhEq, div_sub_div_same, ← map_sub]
    congr 2; ring
  · intro hBad
    have hDvdNum : P ∣ (f₁ - h).num := (qModEq_iff_isCoprime_denom_and_dvd_num.mp hBad).2
    have hDiffEq : f₁ - h =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X * (Polynomial.X - 1)) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1) := by
      rw [hf₁Eq, hhEq, div_sub_div_same, ← map_sub]; congr 2; ring
    have hDvdProd : P ∣ Polynomial.X * (Polynomial.X - 1) :=
      hDvdNum.trans (hDiffEq ▸ num_div_dvd (Polynomial.X * (Polynomial.X - 1)) hLin1)
    have hCancel : Polynomial.X - (1 : Polynomial ℚ) ∣ Polynomial.X := by
      dsimp only [P] at hDvdProd; rw [sq] at hDvdProd
      exact (mul_dvd_mul_iff_right hLinm1).mp hDvdProd
    have hEval := Polynomial.dvd_iff_isRoot.mp hCancel
    simp [Polynomial.IsRoot] at hEval

end RatFunc

namespace IsFractionRing

/-! ### $m$-Integrality and Modular Congruence in Fraction Fields of Domains -/

section Defs

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-- An element $x \in K$ is $m$-integral over $R$ (`IsFractionRing.IsModIntegral R m x`) if
$x = a / b$ for some $a, b \in R$ with $b \ne 0$ and $b$ relatively prime to $m$ in $R$. -/
@[expose]
def IsModIntegral (m : R) (x : K) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ IsRelPrime b m ∧ x = algebraMap R K a / algebraMap R K b

/-- Definitional unfolding of `IsFractionRing.IsModIntegral`. -/
theorem isModIntegral_def (m : R) (x : K) :
    IsModIntegral R m x =
      (∃ a b : R, b ≠ 0 ∧ IsRelPrime b m ∧ x = algebraMap R K a / algebraMap R K b) :=
  rfl

@[grind =]
theorem isModIntegral_iff {m : R} {x : K} :
    IsModIntegral R m x ↔
      ∃ a b : R, b ≠ 0 ∧ IsRelPrime b m ∧ x = algebraMap R K a / algebraMap R K b :=
  Iff.rfl

/-- Two elements $x, y \in K$ are congruent modulo $m \in R$ (`IsFractionRing.ModEq R m x y`) if
$x - y = (m a) / b$ for some $a, b \in R$ with $b \ne 0$ and $b$ relatively prime to $m$ in $R$. -/
@[expose]
def ModEq (m : R) (x y : K) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ IsRelPrime b m ∧ x - y = algebraMap R K (m * a) / algebraMap R K b

/-- Definitional unfolding of `IsFractionRing.ModEq`. -/
theorem modEq_def (m : R) (x y : K) :
    ModEq R m x y =
      (∃ a b : R, b ≠ 0 ∧ IsRelPrime b m ∧
        x - y = algebraMap R K (m * a) / algebraMap R K b) :=
  rfl

@[grind =]
theorem modEq_iff {m : R} {x y : K} :
    ModEq R m x y ↔
      ∃ a b : R, b ≠ 0 ∧ IsRelPrime b m ∧
        x - y = algebraMap R K (m * a) / algebraMap R K b :=
  Iff.rfl

end Defs

section CommRing

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-- Negation preserves $m$-integrality in `K`. -/
theorem IsModIntegral.neg {m : R} {x : K} (hx : IsModIntegral R m x) :
    IsModIntegral R m (-x) := by
  obtain ⟨a, b, hb0, hbRel, rfl⟩ := hx
  exact ⟨-a, b, hb0, hbRel, by rw [map_neg, neg_div]⟩

/-- Weakening the modulus along divisibility $d \mid m$ preserves `IsFractionRing.IsModIntegral`. -/
theorem IsModIntegral.of_dvd {d m : R} {x : K}
    (hdm : d ∣ m) (hx : IsModIntegral R m x) :
    IsModIntegral R d x := by
  obtain ⟨a, b, hb0, hbRel, rfl⟩ := hx
  exact ⟨a, b, hb0, hbRel.of_dvd_right hdm, rfl⟩

/-- Equality rewriting on both sides of `IsFractionRing.ModEq`. -/
theorem ModEq.congr {m : R} {x₁ y₁ x₂ y₂ : K}
    (h : ModEq R m x₁ y₁) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    ModEq R m x₂ y₂ :=
  hx ▸ hy ▸ h

/-- `IsFractionRing.ModEq R m` is symmetric. -/
@[symm]
theorem ModEq.symm {m : R} {x y : K} (h : ModEq R m x y) : ModEq R m y x := by
  obtain ⟨a, b, hb0, hbRel, hxy⟩ := h
  exact ⟨-a, b, hb0, hbRel, by rw [show y - x = -(x - y) by ring, hxy, mul_neg, map_neg, neg_div]⟩

/-- Negation preserves `IsFractionRing.ModEq R m`. -/
theorem ModEq.neg {m : R} {x y : K} (h : ModEq R m x y) :
    ModEq R m (-x) (-y) := by
  obtain ⟨a, b, hb0, hbRel, hxy⟩ := h.symm
  exact ⟨a, b, hb0, hbRel, by rw [show -x - -y = y - x by ring, hxy]⟩

/-- Weakening the modulus along divisibility $d \mid m$ preserves `IsFractionRing.ModEq`. -/
theorem ModEq.of_dvd {d m : R} {x y : K}
    (hdm : d ∣ m) (h : ModEq R m x y) :
    ModEq R d x y := by
  obtain ⟨c, rfl⟩ := hdm
  obtain ⟨a, b, hb0, hbRel, hxy⟩ := h
  exact ⟨c * a, b, hb0, hbRel.of_dvd_right (dvd_mul_right d c), by rw [← mul_assoc, hxy]⟩

end CommRing

section Nontrivial

variable {R : Type*} [CommRing R] [Nontrivial R] {K : Type*} [Field K] [Algebra R K]

/-- Every image `algebraMap R K r` is $m$-integral in `K`. -/
theorem isModIntegral_algebraMap (m r : R) : IsModIntegral R m (algebraMap R K r) :=
  ⟨r, 1, one_ne_zero, isRelPrime_one_left, by simp⟩

/-- Zero is $m$-integral in `K`. -/
theorem isModIntegral_zero (m : R) : IsModIntegral R m (0 : K) :=
  ⟨0, 1, one_ne_zero, isRelPrime_one_left, by simp⟩

/-- One is $m$-integral in `K`. -/
theorem isModIntegral_one (m : R) : IsModIntegral R m (1 : K) :=
  ⟨1, 1, one_ne_zero, isRelPrime_one_left, by simp⟩

/-- `IsFractionRing.ModEq R m` is reflexive. -/
@[refl]
theorem ModEq.refl (m : R) (x : K) : ModEq R m x x :=
  ⟨0, 1, one_ne_zero, isRelPrime_one_left, by simp⟩

end Nontrivial

section Decomposition

variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
variable {K : Type*} [Field K] [Algebra R K]

/-- Multiplication preserves $m$-integrality in `K`. -/
theorem IsModIntegral.mul {m : R} {x y : K}
    (hx : IsModIntegral R m x) (hy : IsModIntegral R m y) :
    IsModIntegral R m (x * y) := by
  obtain ⟨a₁, b₁, hb₁, hRel₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hRel₂, rfl⟩ := hy
  exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, hRel₁.mul_left hRel₂,
    by rw [div_mul_div_comm, map_mul, map_mul]⟩

/-- Natural powers preserve $m$-integrality in `K`. -/
theorem IsModIntegral.pow {m : R} {x : K} (hx : IsModIntegral R m x) (n : ℕ) :
    IsModIntegral R m (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isModIntegral_one m
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- Finite products of $m$-integral elements in `K` are $m$-integral. -/
theorem isModIntegral_prod {ι : Type*} {m : R} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsModIntegral R m (f i)) :
    IsModIntegral R m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isModIntegral_one m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Left multiplication of a congruence by an $m$-integral element. -/
theorem ModEq.mul_left {m : R} {c x y : K}
    (hc : IsModIntegral R m c) (h : ModEq R m x y) :
    ModEq R m (c * x) (c * y) := by
  obtain ⟨ac, bc, hbc0, hbcRel, rfl⟩ := hc
  obtain ⟨a, b, hb0, hbRel, hxy⟩ := h
  refine ⟨ac * a, bc * b, mul_ne_zero hbc0 hb0, hbcRel.mul_left hbRel, ?_⟩
  rw [← mul_sub, hxy, div_mul_div_comm, ← map_mul, ← map_mul]; congr 2; ring

/-- Right multiplication of a congruence by an $m$-integral element. -/
theorem ModEq.mul_right {m : R} {c x y : K}
    (hc : IsModIntegral R m c) (h : ModEq R m x y) :
    ModEq R m (x * c) (y * c) := by
  rw [mul_comm x c, mul_comm y c]; exact h.mul_left hc

end Decomposition

section FractionRingDecomposition

variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Addition preserves $m$-integrality in `K`. -/
theorem IsModIntegral.add {m : R} {x y : K}
    (hx : IsModIntegral R m x) (hy : IsModIntegral R m y) :
    IsModIntegral R m (x + y) := by
  obtain ⟨a₁, b₁, hb₁, hRel₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hRel₂, rfl⟩ := hy
  have hb₁K : algebraMap R K b₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb₁
  have hb₂K : algebraMap R K b₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb₂
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, hRel₁.mul_left hRel₂, ?_⟩
  rw [div_add_div _ _ hb₁K hb₂K, map_add, map_mul, map_mul, map_mul]; ring

/-- Subtraction preserves $m$-integrality in `K`. -/
theorem IsModIntegral.sub {m : R} {x y : K}
    (hx : IsModIntegral R m x) (hy : IsModIntegral R m y) :
    IsModIntegral R m (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Finite sums of $m$-integral elements in `K` are $m$-integral. -/
theorem isModIntegral_sum {ι : Type*} {m : R} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsModIntegral R m (f i)) :
    IsModIntegral R m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isModIntegral_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Addition of modular congruences in `IsFractionRing R K`. -/
theorem ModEq.add {m : R} {x₁ y₁ x₂ y₂ : K}
    (h₁ : ModEq R m x₁ y₁) (h₂ : ModEq R m x₂ y₂) :
    ModEq R m (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨a₁, b₁, hb₁, hRel₁, eq₁⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, hRel₂, eq₂⟩ := h₂
  have hb₁K : algebraMap R K b₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb₁
  have hb₂K : algebraMap R K b₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb₂
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, hRel₁.mul_left hRel₂, ?_⟩
  rw [show (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) by ring, eq₁, eq₂,
    div_add_div _ _ hb₁K hb₂K]
  simp only [map_mul, map_add]; ring

/-- `IsFractionRing.ModEq R m` is transitive. -/
@[trans]
theorem ModEq.trans {m : R} {x y z : K}
    (h₁ : ModEq R m x y) (h₂ : ModEq R m y z) :
    ModEq R m x z := by
  obtain ⟨a, b, hb0, hbRel, hEq⟩ := h₁.add h₂
  exact ⟨a, b, hb0, hbRel, by rw [show x - z = (x + y) - (y + z) by ring, hEq]⟩

/-- Subtraction of modular congruences in `IsFractionRing R K`. -/
theorem ModEq.sub {m : R} {x₁ y₁ x₂ y₂ : K}
    (h₁ : ModEq R m x₁ y₁) (h₂ : ModEq R m x₂ y₂) :
    ModEq R m (x₁ - x₂) (y₁ - y₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- If $x \equiv y \pmod{m}$ and $y$ is $m$-integral, then $x$ is $m$-integral. -/
theorem ModEq.isModIntegral_left {m : R} {x y : K}
    (h : ModEq R m x y) (hy : IsModIntegral R m y) :
    IsModIntegral R m x := by
  obtain ⟨a, b, hb0, hbRel, hxy⟩ := h
  have hDiff : IsModIntegral R m (x - y) := ⟨m * a, b, hb0, hbRel, hxy⟩
  simpa only [sub_add_cancel] using hDiff.add hy

/-- If $x \equiv y \pmod{m}$ and $x$ is $m$-integral, then $y$ is $m$-integral. -/
theorem ModEq.isModIntegral_right {m : R} {x y : K}
    (h : ModEq R m x y) (hx : IsModIntegral R m x) :
    IsModIntegral R m y :=
  h.symm.isModIntegral_left hx

/-- Multiplication of modular congruences between $m$-integral elements in `K`. -/
theorem ModEq.mul {m : R} {x₁ y₁ x₂ y₂ : K}
    (hx₁ : IsModIntegral R m x₁) (hy₂ : IsModIntegral R m y₂)
    (h₁ : ModEq R m x₁ y₁) (h₂ : ModEq R m x₂ y₂) :
    ModEq R m (x₁ * x₂) (y₁ * y₂) :=
  (h₂.mul_left hx₁).trans (h₁.mul_right hy₂)

/-- Natural powers preserve modular congruence on $m$-integral elements in `K`. -/
theorem ModEq.pow {m : R} {x y : K}
    (hx : IsModIntegral R m x) (h : ModEq R m x y) (n : ℕ) :
    ModEq R m (x ^ n) (y ^ n) := by
  have hy : IsModIntegral R m y := h.isModIntegral_right hx
  induction n with
  | zero => simp only [pow_zero, ModEq.refl]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul (hx.pow n) hy h

/-- Finite sums preserve `IsFractionRing.ModEq R m`. -/
theorem ModEq.sum {ι : Type*} {m : R} (s : Finset ι) {f g : ι → K}
    (h : ∀ i ∈ s, ModEq R m (f i) (g i)) :
    ModEq R m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite products of $m$-integral elements preserve `IsFractionRing.ModEq R m`. -/
theorem ModEq.prod {ι : Type*} {m : R} (s : Finset ι) {f g : ι → K}
    (hf : ∀ i ∈ s, IsModIntegral R m (f i)) (h : ∀ i ∈ s, ModEq R m (f i) (g i)) :
    ModEq R m (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hMem := Finset.mem_insert_self a s
    have hSub : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hgInt : IsModIntegral R m (∏ i ∈ s, g i) :=
      isModIntegral_prod s g fun i hi ↦ (h i (hSub i hi)).isModIntegral_right (hf i (hSub i hi))
    exact (h a hMem).mul (hf a hMem) hgInt
      (ih (fun i hi ↦ hf i (hSub i hi)) (fun i hi ↦ h i (hSub i hi)))

end FractionRingDecomposition

section FractionRingSpecialization

variable {R : Type*} [CommRing R] [DecompositionMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### Fraction-Field Homomorphism Specialization -/

/-- Specialization of a fraction-field congruence along a ring homomorphism $\varphi : R \to S$ from
a decomposition ring $R$ (in particular any unique factorization domain) to an integral domain $S$,
assuming the product denominator $\varphi(d_x)\varphi(d_y)$ is relatively prime to $N$ in $S$. -/
theorem ModEq.map_div_of_isRelPrime_mul {S : Type*} [CommRing S] [IsDomain S]
    {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
    (φ : R →+* S) {m : R} {N : S} {nx dx ny dy : R} (hN : N ∣ φ m)
    (hMod : ModEq R m (algebraMap R K nx / algebraMap R K dx)
      (algebraMap R K ny / algebraMap R K dy))
    (hdx0 : φ dx ≠ 0) (hdy0 : φ dy ≠ 0)
    (hRelMul : IsRelPrime (φ dx * φ dy) N) :
    ModEq S N (algebraMap S L (φ nx) / algebraMap S L (φ dx))
      (algebraMap S L (φ ny) / algebraMap S L (φ dy)) := by
  have hdxK : algebraMap R K dx ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
      fun h0 ↦ hdx0 (by rw [h0, map_zero])
  have hdyK : algebraMap R K dy ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
      fun h0 ↦ hdy0 (by rw [h0, map_zero])
  obtain ⟨a, b, hb0, hbRel, hEqK⟩ := hMod
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
  rw [div_sub_div _ _ hdxK hdyK] at hEqK
  have hCrossK := (div_eq_div_iff (mul_ne_zero hdxK hdyK) hbK).mp hEqK
  have hCrossR : (nx * dy - ny * dx) * b = m * a * (dx * dy) := by
    apply IsFractionRing.injective R K
    calc algebraMap R K ((nx * dy - ny * dx) * b)
        = (algebraMap R K nx * algebraMap R K dy - algebraMap R K dx * algebraMap R K ny) *
            algebraMap R K b := by simp only [map_mul, map_sub]; ring
      _ = algebraMap R K (m * a) * (algebraMap R K dx * algebraMap R K dy) := hCrossK
      _ = algebraMap R K (m * a * (dx * dy)) := by simp only [map_mul]
  obtain ⟨q, hq⟩ : m ∣ nx * dy - ny * dx :=
    hbRel.symm.dvd_of_dvd_mul_right ⟨a * (dx * dy), by rw [hCrossR]; ring⟩
  obtain ⟨u, hu⟩ := hN
  have hMapDiff : φ nx * φ dy - φ ny * φ dx = N * (u * φ q) := by
    have hφ := congrArg φ hq; simp only [map_sub, map_mul, hu] at hφ; rw [hφ, mul_assoc]
  have hφdxL : algebraMap S L (φ dx) ≠ 0 :=
    (map_ne_zero_iff (algebraMap S L) (IsFractionRing.injective S L)).mpr hdx0
  have hφdyL : algebraMap S L (φ dy) ≠ 0 :=
    (map_ne_zero_iff (algebraMap S L) (IsFractionRing.injective S L)).mpr hdy0
  refine ⟨u * φ q, φ dx * φ dy, mul_ne_zero hdx0 hdy0, hRelMul, ?_⟩
  rw [div_sub_div _ _ hφdxL hφdyL]
  have hNumEq : algebraMap S L (φ nx) * algebraMap S L (φ dy) -
      algebraMap S L (φ dx) * algebraMap S L (φ ny) = algebraMap S L (N * (u * φ q)) := by
    rw [← hMapDiff]; simp only [map_sub, map_mul]; ring
  rw [hNumEq, ← map_mul]

/-- UFD homomorphism specialization theorem: if $\varphi : R \to S$ is a ring homomorphism from a
decomposition ring $R$ (in particular any unique factorization domain) to a primal integral domain
$S$ (in particular any unique factorization domain, polynomial ring, multivariate polynomial ring,
or field), $N \mid \varphi(m)$, $n_x / d_x \equiv n_y / d_y \pmod{m}$ in $\mathrm{Frac}(R)$, and
$\varphi(d_x), \varphi(d_y)$ are nonzero and relatively prime to $N$ in $S$, then
$\varphi(n_x) / \varphi(d_x) \equiv \varphi(n_y) / \varphi(d_y) \pmod{N}$ in $\mathrm{Frac}(S)$. -/
theorem ModEq.map_div {S : Type*} [CommRing S] [IsDomain S] [DecompositionMonoid S]
    {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
    (φ : R →+* S) {m : R} {N : S} {nx dx ny dy : R} (hN : N ∣ φ m)
    (hMod : ModEq R m (algebraMap R K nx / algebraMap R K dx)
      (algebraMap R K ny / algebraMap R K dy))
    (hdx0 : φ dx ≠ 0) (hdy0 : φ dy ≠ 0)
    (hdxN : IsRelPrime (φ dx) N) (hdyN : IsRelPrime (φ dy) N) :
    ModEq S N (algebraMap S L (φ nx) / algebraMap S L (φ dx))
      (algebraMap S L (φ ny) / algebraMap S L (φ dy)) :=
  ModEq.map_div_of_isRelPrime_mul φ hN hMod hdx0 hdy0 (hdxN.mul_left hdyN)

end FractionRingSpecialization

section UFD

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### Reduced-Fraction Characterization and UFD Chinese Remainder Theorem -/

private lemma den_dvd_and_cross_of_eq_div {a b : R} {z : K} (hb0 : b ≠ 0)
    (hz : z = algebraMap R K a / algebraMap R K b) :
    (den R z : R) ∣ b ∧ num R z * b = a * (den R z : R) := by
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
  have hdK : algebraMap R K (den R z : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den R z).property
  have hCross : num R z * b = a * (den R z : R) := by
    apply IsFractionRing.injective R K
    simpa only [map_mul] using (div_eq_div_iff hdK hbK).mp (by rw [mk'_num_den', hz])
  exact ⟨(num_den_reduced R z).symm.dvd_of_dvd_mul_left ⟨a, by rw [hCross, mul_comm]⟩, hCross⟩

/-- Over a unique factorization domain $R$, an element $x \in \mathrm{Frac}(R)$ is $m$-integral if
and only if its reduced denominator `IsFractionRing.den R x` is relatively prime to $m$. -/
theorem isModIntegral_iff_isRelPrime_den {m : R} {x : K} :
    IsModIntegral R m x ↔ IsRelPrime (den R x : R) m :=
  ⟨fun ⟨_, _, hb0, hbRel, hx⟩ ↦ hbRel.of_dvd_left (den_dvd_and_cross_of_eq_div hb0 hx).1,
    fun hRel ↦
      ⟨num R x, den R x, nonZeroDivisors.ne_zero (den R x).property, hRel, (mk'_num_den' R x).symm⟩⟩

/-- Over a unique factorization domain $R$, $x \equiv y \pmod{m}$ in $\mathrm{Frac}(R)$ holds if
and only if `den R (x - y)` is relatively prime to $m$ and $m$ divides `num R (x - y)`. -/
theorem modEq_iff_isRelPrime_den_and_dvd_num {m : R} {x y : K} :
    ModEq R m x y ↔ IsRelPrime (den R (x - y) : R) m ∧ m ∣ num R (x - y) := by
  refine ⟨?_, fun ⟨hRel, a, ha⟩ ↦
    ⟨a, den R (x - y), nonZeroDivisors.ne_zero (den R (x - y)).property, hRel,
      by rw [← ha, mk'_num_den']⟩⟩
  rintro ⟨a, b, hb0, hbRel, hxy⟩
  obtain ⟨hDvdDen, hCross⟩ := den_dvd_and_cross_of_eq_div hb0 hxy
  exact ⟨hbRel.of_dvd_left hDvdDen,
    hbRel.symm.dvd_of_dvd_mul_right ⟨a * (den R (x - y) : R), by rw [hCross]; ring⟩⟩

/-- Chinese remainder theorem in the fraction field of a unique factorization domain: if $m_1$ and
$m_2$ are relatively prime in $R$, then congruences modulo $m_1$ and modulo $m_2$ combine to
modulus $m_1 m_2$. -/
theorem ModEq.mul_of_isRelPrime {m₁ m₂ : R} {x y : K}
    (hRel : IsRelPrime m₁ m₂) (h₁ : ModEq R m₁ x y) (h₂ : ModEq R m₂ x y) :
    ModEq R (m₁ * m₂) x y := by
  rw [modEq_iff_isRelPrime_den_and_dvd_num] at h₁ h₂ ⊢
  exact ⟨h₁.1.mul_right h₂.1, hRel.mul_dvd h₁.2 h₂.2⟩

/-- Pairwise Chinese remainder theorem for finite families of pairwise relatively prime moduli in
the fraction field of a unique factorization domain. -/
theorem modEq_prod_of_pairwise_isRelPrime {ι : Type*} (s : Finset ι) (m : ι → R) {x y : K}
    (hPair : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (m i) (m j))
    (hMod : ∀ i ∈ s, ModEq R (m i) x y) :
    ModEq R (∏ i ∈ s, m i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, modEq_iff_isRelPrime_den_and_dvd_num]
    exact ⟨isRelPrime_one_right, one_dvd _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hRelProd : IsRelPrime (m a) (∏ i ∈ s, m i) :=
      IsRelPrime.prod_right fun i hi ↦
        hPair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (by rintro rfl; exact ha hi)
    exact ModEq.mul_of_isRelPrime hRelProd (hMod a (Finset.mem_insert_self a s))
      (ih (hPair.mono fun _ hi ↦ Finset.mem_insert_of_mem hi)
        fun i hi ↦ hMod i (Finset.mem_insert_of_mem hi))

end UFD

/-! ### Bridge Between `IsFractionRing` over `Polynomial R` and `RatFunc` -/

section PolynomialBridge

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over `Polynomial R`, `IsFractionRing.IsModIntegral` on `RatFunc R` agrees with
`PaperLib.RatFunc.IsQLocalAt`. -/
@[simp]
theorem isQLocalAt_polynomial_iff {P : Polynomial R} {f : RatFunc R} :
    IsFractionRing.IsModIntegral (Polynomial R) P f ↔ PaperLib.RatFunc.IsQLocalAt P f :=
  ⟨fun ⟨a, b, hb0, hbRel, hf⟩ ↦ ⟨a, b, hb0, hf, hbRel⟩,
    fun ⟨a, b, hb0, hf, hbRel⟩ ↦ ⟨a, b, hb0, hbRel, hf⟩⟩

/-- Over `Polynomial R`, `IsFractionRing.ModEq` on `RatFunc R` agrees with
`PaperLib.RatFunc.QModEq`. -/
@[simp]
theorem modEq_polynomial_iff_qModEq {P : Polynomial R} {f g : RatFunc R} :
    IsFractionRing.ModEq (Polynomial R) P f g ↔ PaperLib.RatFunc.QModEq P f g :=
  ⟨fun ⟨a, b, hb0, hbRel, hfg⟩ ↦ ⟨P * a, b, hb0, hfg, ⟨a, rfl⟩, hbRel⟩,
    fun ⟨_, A₂, hA₂, hfg, ⟨a, ha⟩, hrel⟩ ↦ ⟨a, A₂, hA₂, hrel, ha ▸ hfg⟩⟩

end PolynomialBridge

/-! ### Bridge Between `IsFractionRing` over `ℤ` and `Rat` -/

section IntBridge

/-- Over `ℤ`, `IsFractionRing.IsModIntegral` on `ℚ` agrees with `Rat.IsModIntegral M.natAbs`. -/
@[grind =]
theorem isModIntegral_int_iff {M : ℤ} {x : ℚ} :
    IsFractionRing.IsModIntegral ℤ M x ↔ Rat.IsModIntegral M.natAbs x := by
  rw [isModIntegral_iff_isRelPrime_den, isRelPrime_iff_isCoprime,
    Int.isCoprime_iff_nat_coprime, Rat.isFractionRingDen, Rat.isModIntegral_iff]

/-- Over `ℤ` with a natural-number modulus `(M : ℤ)`, `IsFractionRing.IsModIntegral` on `ℚ`
agrees with `Rat.IsModIntegral M`. -/
@[grind =]
theorem isModIntegral_int_natCast_iff {M : ℕ} {x : ℚ} :
    IsFractionRing.IsModIntegral ℤ (M : ℤ) x ↔ Rat.IsModIntegral M x := by
  simpa only [Int.natAbs_natCast] using isModIntegral_int_iff (M := (M : ℤ)) (x := x)

/-- Over `ℤ`, `IsFractionRing.ModEq` on `ℚ` agrees with `Rat.QModEq M.natAbs`. -/
@[grind =]
theorem modEq_int_iff {M : ℤ} {x y : ℚ} :
    IsFractionRing.ModEq ℤ M x y ↔ Rat.QModEq M.natAbs x y := by
  rw [modEq_iff_isRelPrime_den_and_dvd_num, isRelPrime_iff_isCoprime,
    Int.isCoprime_iff_nat_coprime, Rat.isFractionRingDen,
    (Rat.isFractionRingNum (x - y)).dvd_iff_dvd_right, ← Int.natAbs_dvd, Rat.qModEq_iff]

/-- Over `ℤ` with a natural-number modulus `(M : ℤ)`, `IsFractionRing.ModEq` on `ℚ`
agrees with `Rat.QModEq M`. -/
@[grind =]
theorem modEq_int_natCast_iff {M : ℕ} {x y : ℚ} :
    IsFractionRing.ModEq ℤ (M : ℤ) x y ↔ Rat.QModEq M x y := by
  simpa only [Int.natAbs_natCast] using modEq_int_iff (M := (M : ℤ)) (x := x) (y := y)

end IntBridge

end IsFractionRing
