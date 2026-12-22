module

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.Ideal.Quotient.Totient

/-!
# Polynomial Euler Totient, Monic Divisors, and Multiplicative Order over Finite Fields

Over a field `F` (especially a finite field of cardinality `q = Nat.card F`), the quotient ring
`F[X] ⧸ Ideal.span {f}` has cardinality `q ^ f.natDegree` for every nonzero polynomial `f : F[X]`.
Its unit group `(F[X] ⧸ Ideal.span {f})ˣ` defines the polynomial Euler totient
`PaperLib.Polynomial.eulerTotient f`, which is multiplicative on coprime pairs, admits the closed
formula `q ^ (e * deg p) - q ^ ((e - 1) * deg p)` on powers of irreducibles over a finite field,
and satisfies the divisor-sum identity
`∑ g ∈ f.monicDivisors, PaperLib.Polynomial.eulerTotient g = q ^ f.natDegree`.

For polynomials with nonzero constant term (`f ≠ 0` and `f.coeff 0 ≠ 0`), the residue class of
`X` modulo `Ideal.span {f}` is a unit whose multiplicative order defines
`PaperLib.Polynomial.polyOrder f`, characterized over finite fields as the least positive integer
`r` such that `f ∣ X ^ r - 1`.

## Main declarations

* `PaperLib.Polynomial.eulerTotient`, `PaperLib.Polynomial.natCard_quotient_span`,
  `PaperLib.Polynomial.eulerTotient_mul_of_isCoprime`,
  `PaperLib.Polynomial.eulerTotient_irreducible_pow`, `PaperLib.Polynomial.eulerTotient_X_sub_C`:
  polynomial Euler totient, quotient cardinality, Chinese remainder multiplicativity, prime-power
  formula, and linear specialization.
* `PaperLib.Polynomial.mem_monicDivisors`, `PaperLib.Polynomial.sum_monicDivisors_eulerTotient`:
  monic divisor membership and the divisor-sum identity over `F`.
* `PaperLib.Polynomial.polyOrder`, `PaperLib.Polynomial.dvd_X_pow_sub_one_iff_polyOrder_dvd`,
  `PaperLib.Polynomial.dvd_X_pow_polyOrder_sub_one`, `PaperLib.Polynomial.polyOrder_eq_sInf`:
  multiplicative order of a polynomial and its divisibility and least-positive-exponent
  characterizations.
* `PaperLib.Polynomial.eulerTotient_X_sub_one_zmod_two`,
  `PaperLib.Polynomial.eulerTotient_X_sq_add_X_add_one_zmod_two`,
  `PaperLib.Polynomial.polyOrder_X_sq_add_X_add_one_zmod_two`,
  `PaperLib.Polynomial.polyOrder_X_zmod_two`: concrete positive and negative witnesses over
  `ZMod 2`.

## References

* Maithri K., Vadiraja Bhatta G. R., Indira K. P., Prasanna Poojary, *On \(\mathbb{F}_q\)-Order
  of Polynomials and Properties of \(r\)-Primitive and \(k\)-Normal Elements over Finite
  Fields*, arXiv:2601.09201 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section Totient

variable {F : Type*} [Field F]

/-- The polynomial Euler totient function over a field `F`: the cardinality of the unit group
`(F[X] ⧸ Ideal.span {f})ˣ` for `f ≠ 0`, and `0` when `f = 0`. -/
noncomputable def eulerTotient (f : F[X]) : ℕ :=
  @ite ℕ (f = 0) (Classical.propDecidable _) 0 (Nat.card (F[X] ⧸ Ideal.span {f})ˣ)

/-- Unfolding identity for `PaperLib.Polynomial.eulerTotient`. -/
theorem eulerTotient_def (f : F[X]) :
    eulerTotient f =
      @ite ℕ (f = 0) (Classical.propDecidable _) 0 (Nat.card (F[X] ⧸ Ideal.span {f})ˣ) :=
  (rfl)

/-- Evaluation of `PaperLib.Polynomial.eulerTotient` on a nonzero polynomial. -/
theorem eulerTotient_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    eulerTotient f = Nat.card (F[X] ⧸ Ideal.span {f})ˣ := by
  classical
  simp [eulerTotient_def, hf]

/-- The polynomial Euler totient of `0` is `0`. -/
@[simp]
theorem eulerTotient_zero : eulerTotient (0 : F[X]) = 0 := by
  classical
  simp [eulerTotient_def]

/-- The polynomial Euler totient of `1` is `1`. -/
@[simp]
theorem eulerTotient_one : eulerTotient (1 : F[X]) = 1 := by
  rw [eulerTotient_of_ne_zero one_ne_zero]
  have htop : Ideal.span {(1 : F[X])} = ⊤ := Ideal.span_singleton_one
  have : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact Nat.card_unique

/-- For any nonzero constant `c : F`, the polynomial Euler totient of `C c` is `1`. -/
theorem eulerTotient_C {c : F} (hc : c ≠ 0) : eulerTotient (C c) = 1 := by
  rw [eulerTotient_of_ne_zero (C_ne_zero.mpr hc)]
  have htop : Ideal.span {C c} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have : Subsingleton (F[X] ⧸ Ideal.span {C c}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact Nat.card_unique

/-- Associated polynomials have equal polynomial Euler totient. -/
theorem eulerTotient_of_associated {f g : F[X]} (h : Associated f g) :
    eulerTotient f = eulerTotient g := by
  rcases eq_or_ne f 0 with rfl | hf
  · obtain rfl := associated_zero_iff.mp h.symm
    rfl
  · have hg : g ≠ 0 := fun h0 ↦ hf (associated_zero_iff.mp (h0 ▸ h))
    rw [eulerTotient_of_ne_zero hf, eulerTotient_of_ne_zero hg]
    have hspan : Ideal.span {f} = Ideal.span {g} :=
      Ideal.span_singleton_eq_span_singleton.mpr h
    exact Nat.card_congr (Units.mapEquiv (Ideal.quotEquivOfEq hspan).toMulEquiv).toEquiv

/-- Normalizing a polynomial preserves its Euler totient. -/
theorem eulerTotient_normalize [NormalizationMonoid F] (f : F[X]) :
    eulerTotient (normalize f) = eulerTotient f :=
  eulerTotient_of_associated (normalize_associated f)

/-- For every nonzero polynomial `f : F[X]`, the quotient ring `F[X] ⧸ Ideal.span {f}` has
cardinality `Nat.card F ^ f.natDegree`. -/
theorem natCard_quotient_span {f : F[X]} (hf : f ≠ 0) :
    Nat.card (F[X] ⧸ Ideal.span {f}) = Nat.card F ^ f.natDegree := by
  let e : (F[X] ⧸ Ideal.span {f}) ≃ (Fin (AdjoinRoot.powerBasis hf).dim → F) :=
    (AdjoinRoot.powerBasis hf).basis.equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_fun, AdjoinRoot.powerBasis_dim hf, Nat.card_fin]

/-- **Multiplicativity of Polynomial Euler Totient**: for coprime polynomials `f, g : F[X]`,
`eulerTotient (f * g) = eulerTotient f * eulerTotient g`. -/
theorem eulerTotient_mul_of_isCoprime {f g : F[X]} (h : IsCoprime f g) :
    eulerTotient (f * g) = eulerTotient f * eulerTotient g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hcop : IsCoprime (Ideal.span {f}) (Ideal.span {g}) := by
    obtain ⟨a, b, hab⟩ := h
    exact Ideal.isCoprime_iff_exists.mpr
      ⟨a * f, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
       b * g, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), hab⟩
  have hmul_inf : Ideal.span {f * g} = Ideal.span {f} ⊓ Ideal.span {g} := by
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.mul_eq_inf_of_isCoprime hcop]
  let e : F[X] ⧸ Ideal.span {f * g} ≃+*
      (F[X] ⧸ Ideal.span {f}) × (F[X] ⧸ Ideal.span {g}) :=
    (Ideal.quotEquivOfEq hmul_inf).trans
      (Ideal.quotientInfEquivQuotientProd (Ideal.span {f}) (Ideal.span {g}) hcop)
  let eu : (F[X] ⧸ Ideal.span {f * g})ˣ ≃
      (F[X] ⧸ Ideal.span {f})ˣ × (F[X] ⧸ Ideal.span {g})ˣ :=
    ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  rw [eulerTotient_of_ne_zero hfg, eulerTotient_of_ne_zero hf, eulerTotient_of_ne_zero hg,
    Nat.card_congr eu, Nat.card_prod]

private lemma isUnit_mk_iff_isCoprime {f q : F[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) q) ↔ IsCoprime q f := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (F[X] ⧸ Ideal.span {f})ˣ) :
      F[X] ⧸ Ideal.span {f})
    have hqr : Ideal.Quotient.mk (Ideal.span {f}) (q * r) = 1 := by
      rw [map_mul, ← hu, hr, Units.mul_inv]
    have hdvd : f ∣ q * r - 1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hqr)
    obtain ⟨s, hs⟩ := hdvd
    refine ⟨r, -s, ?_⟩
    linear_combination hs
  · rintro ⟨a, b, hab⟩
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {f}) a) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    refine ⟨-b, ?_⟩
    linear_combination hab

end Totient

section TotientFinite

variable {F : Type*} [Field F] [Finite F]

private lemma finite_quotient_span {f : F[X]} (hf : f ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {f}) :=
  let e : (F[X] ⧸ Ideal.span {f}) ≃ (Fin (AdjoinRoot.powerBasis hf).dim → F) :=
    (AdjoinRoot.powerBasis hf).basis.equivFun.toEquiv
  Finite.of_equiv (Fin (AdjoinRoot.powerBasis hf).dim → F) e.symm

/-- Every nonzero polynomial over a finite field has positive Euler totient. -/
theorem eulerTotient_pos {f : F[X]} (hf : f ≠ 0) : 0 < eulerTotient f := by
  rw [eulerTotient_of_ne_zero hf]
  have : Finite (F[X] ⧸ Ideal.span {f}) := finite_quotient_span hf
  exact Nat.card_pos

/-- **Prime-Power Formula for Polynomial Euler Totient**: for an irreducible polynomial `p : F[X]`
and `1 ≤ e`,
`eulerTotient (p ^ e) = Nat.card F ^ (e * p.natDegree) - Nat.card F ^ ((e - 1) * p.natDegree)`. -/
theorem eulerTotient_irreducible_pow {p : F[X]} (hp : Irreducible p) {e : ℕ} (he : 1 ≤ e) :
    eulerTotient (p ^ e) =
      Nat.card F ^ (e * p.natDegree) - Nat.card F ^ ((e - 1) * p.natDegree) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp0
  have he0 : e ≠ 0 := by omega
  have hmax : (Ideal.span {p} : Ideal F[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp
  have hcard_mul := Ideal.card_units_quotient_pow_mul_card_quotient (Ideal.span {p}) he0
  rw [Ideal.span_singleton_pow] at hcard_mul
  rw [← eulerTotient_of_ne_zero hpe0, natCard_quotient_span hp0,
    natCard_quotient_span hpe0, natDegree_pow] at hcard_mul
  have hq_pos : 0 < Nat.card F ^ p.natDegree := pow_pos Nat.card_pos _
  have he_eq : e * p.natDegree = (e - 1) * p.natDegree + p.natDegree := by
    have : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
    conv_lhs => rw [this, add_mul, one_mul]
  have hrhs : Nat.card F ^ (e * p.natDegree) * (Nat.card F ^ p.natDegree - 1) =
      (Nat.card F ^ ((e - 1) * p.natDegree) * (Nat.card F ^ p.natDegree - 1)) *
        Nat.card F ^ p.natDegree := by
    rw [he_eq, pow_add]
    ring
  rw [hrhs] at hcard_mul
  have htot := Nat.mul_right_cancel hq_pos hcard_mul
  rw [htot, Nat.mul_sub_one, ← pow_add, ← he_eq]

/-- For every `a : F`, the Euler totient of the linear polynomial `X - C a` is `Nat.card F - 1`. -/
theorem eulerTotient_X_sub_C (a : F) : eulerTotient (X - C a) = Nat.card F - 1 := by
  have h := eulerTotient_irreducible_pow (irreducible_X_sub_C a) (le_refl 1)
  simpa using h

end TotientFinite

section MonicDivisorsField

variable {F : Type*} [Field F]

/-- For a nonzero polynomial `f : F[X]`, membership in `f.monicDivisors` characterizes monic
divisors of `f`. -/
theorem mem_monicDivisors {f g : F[X]} (hf : f ≠ 0) :
    g ∈ f.monicDivisors ↔ g.Monic ∧ g ∣ f :=
  mem_monicDivisors_of_ne_zero hf

/-- Associated polynomials have the same finset of monic divisors. -/
theorem monicDivisors_of_associated {f g : F[X]} (h : Associated f g) :
    f.monicDivisors = g.monicDivisors :=
  monicDivisors_associated h

end MonicDivisorsField

section MonicDivisors

variable {F : Type*} [Field F] [Finite F]

/-- The set of monic divisors of a nonzero polynomial `f : F[X]` over a finite field `F` is
finite. -/
theorem finite_monic_dvd {f : F[X]} (hf : f ≠ 0) :
    {g : F[X] | g.Monic ∧ g ∣ f}.Finite := by
  have hfin_deg : Finite (degreeLT F (f.natDegree + 1)) :=
    Finite.of_equiv _ (degreeLTEquiv F (f.natDegree + 1)).toEquiv.symm
  have hsub : {g : F[X] | g.Monic ∧ g ∣ f} ⊆ (degreeLT F (f.natDegree + 1) : Set F[X]) := by
    intro g ⟨hg, hgf⟩
    rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree hg.ne_zero]
    exact_mod_cast Nat.lt_succ_of_le (natDegree_le_of_dvd hgf hf)
  exact (Set.finite_coe_iff.mp hfin_deg).subset hsub

/-- **Divisor-Sum Identity for Polynomial Euler Totient**: for every nonzero polynomial `f : F[X]`
over a finite field `F`, summing `eulerTotient g` over all monic divisors `g` of `f` equals
`Nat.card F ^ f.natDegree`. -/
theorem sum_monicDivisors_eulerTotient {f : F[X]} (hf : f ≠ 0) :
    ∑ g ∈ f.monicDivisors, eulerTotient g = Nat.card F ^ f.natDegree := by
  classical
  let D := {g : F[X] // g ∈ f.monicDivisors}
  let toQuotMap (g : D) : F[X] ⧸ Ideal.span {g.val} →+ F[X] ⧸ Ideal.span {f} :=
    QuotientAddGroup.lift (Ideal.span {g.val}).toAddSubgroup
      ((Ideal.Quotient.mk (Ideal.span {f})).toAddMonoidHom.comp
        (AddMonoidHom.mulLeft (f / g.val)))
      fun q hq ↦ by
        change Ideal.Quotient.mk (Ideal.span {f}) ((f / g.val) * q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hq' : g.val ∣ q := Ideal.mem_span_singleton.mp hq
        have hgm := (mem_monicDivisors hf).mp g.property
        have hmul : g.val * (f / g.val) ∣ (f / g.val) * q := by
          rw [mul_comm g.val (f / g.val)]
          exact mul_dvd_mul_left (f / g.val) hq'
        rwa [EuclideanDomain.mul_div_cancel' hgm.1.ne_zero hgm.2] at hmul
  have toQuot_mk (g : D) (q : F[X]) :
      toQuotMap g (Ideal.Quotient.mk (Ideal.span {g.val}) q) =
        Ideal.Quotient.mk (Ideal.span {f}) ((f / g.val) * q) := rfl
  let Φ : (Σ g : D, (F[X] ⧸ Ideal.span {g.val})ˣ) → F[X] ⧸ Ideal.span {f} :=
    fun p ↦ toQuotMap p.1 p.2.val
  have hdiv_ne_zero {d : F[X]} (hd : d ∣ f) : f / d ≠ 0 := by
    have hd0 : d ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ hd))
    exact right_ne_zero_of_mul (by rwa [EuclideanDomain.mul_div_cancel' hd0 hd])
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨g₁, hg₁⟩, u₁⟩ ⟨⟨g₂, hg₂⟩, u₂⟩ heq
      obtain ⟨q₁, hq₁⟩ := Ideal.Quotient.mk_surjective u₁.val
      obtain ⟨q₂, hq₂⟩ := Ideal.Quotient.mk_surjective u₂.val
      have hcop₁ : IsCoprime q₁ g₁ :=
        isUnit_mk_iff_isCoprime.mp (hq₁ ▸ u₁.isUnit)
      have hcop₂ : IsCoprime q₂ g₂ :=
        isUnit_mk_iff_isCoprime.mp (hq₂ ▸ u₂.isUnit)
      have hgm₁ := (mem_monicDivisors hf).mp hg₁
      have hgm₂ := (mem_monicDivisors hf).mp hg₂
      have heq_mk : Ideal.Quotient.mk (Ideal.span {f}) ((f / g₁) * q₁) =
          Ideal.Quotient.mk (Ideal.span {f}) ((f / g₂) * q₂) := by
        simpa only [Φ, ← hq₁, ← hq₂, toQuot_mk] using heq
      have hf_dvd : f ∣ (f / g₁) * q₁ - (f / g₂) * q₂ :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq_mk)
      have hdiv_step {a b x y : F[X]} (ha : a ∣ f) (hb : b ∣ f)
          (hxy : f ∣ (f / a) * x - (f / b) * y) (hcop : IsCoprime y b) :
          f / a ∣ f / b := by
        have hb0 : b ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ hb))
        have hd₁ : f / a ∣ (f / a) * x - (f / b) * y :=
          dvd_trans (EuclideanDomain.div_dvd_of_dvd ha) hxy
        have hd₂ : f / a ∣ (f / b) * y :=
          (dvd_sub_right (dvd_mul_right (f / a) x)).mp hd₁
        have hd₃ : f / a ∣ (f / b) * b := by
          rw [mul_comm (f / b) b, EuclideanDomain.mul_div_cancel' hb0 hb]
          exact EuclideanDomain.div_dvd_of_dvd ha
        obtain ⟨r, s, hrs⟩ := hcop
        have heqb : r * ((f / b) * y) + s * ((f / b) * b) = f / b := by
          linear_combination (f / b) * hrs
        rw [← heqb]
        exact dvd_add (dvd_mul_of_dvd_right hd₂ r) (dvd_mul_of_dvd_right hd₃ s)
      have hd₁₂ : f / g₁ ∣ f / g₂ := hdiv_step hgm₁.2 hgm₂.2 hf_dvd hcop₂
      have hd₂₁ : f / g₂ ∣ f / g₁ :=
        hdiv_step (x := q₂) hgm₂.2 hgm₁.2 (by simpa only [neg_sub] using dvd_neg.mpr hf_dvd) hcop₁
      have hassoc_div : Associated (f / g₁) (f / g₂) := associated_of_dvd_dvd hd₁₂ hd₂₁
      have hassoc_g : Associated g₁ g₂ := by
        obtain ⟨c, hc⟩ := hassoc_div
        refine ⟨c⁻¹, ?_⟩
        apply mul_right_cancel₀ (hdiv_ne_zero hgm₁.2)
        calc
          g₁ * ↑c⁻¹ * (f / g₁) = g₁ * (f / g₁) * ↑c⁻¹ := by ring
          _ = f * ↑c⁻¹ := by rw [EuclideanDomain.mul_div_cancel' hgm₁.1.ne_zero hgm₁.2]
          _ = g₂ * (f / g₂) * ↑c⁻¹ := by
                rw [EuclideanDomain.mul_div_cancel' hgm₂.1.ne_zero hgm₂.2]
          _ = g₂ * ((f / g₁) * c) * ↑c⁻¹ := by rw [hc]
          _ = g₂ * (f / g₁) := by
                rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have hg_eq : g₁ = g₂ := eq_of_monic_of_associated hgm₁.1 hgm₂.1 hassoc_g
      subst hg_eq
      have hq_dvd : g₁ ∣ q₁ - q₂ := by
        rw [← mul_sub] at hf_dvd
        have hmul : (f / g₁) * g₁ ∣ (f / g₁) * (q₁ - q₂) := by
          rwa [mul_comm (f / g₁) g₁, EuclideanDomain.mul_div_cancel' hgm₁.1.ne_zero hgm₁.2]
        exact (mul_dvd_mul_iff_left (hdiv_ne_zero hgm₁.2)).mp hmul
      have hu_eq : u₁ = u₂ := Units.ext <| by
        rw [← hq₁, ← hq₂, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact hq_dvd
      cases hu_eq
      rfl
    · intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      set d := EuclideanDomain.gcd a f
      have hd_dvd_a : d ∣ a := EuclideanDomain.gcd_dvd_left a f
      have hd_dvd_f : d ∣ f := EuclideanDomain.gcd_dvd_right a f
      have hd0 : d ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ hd_dvd_f))
      have hfd0 : f / d ≠ 0 := hdiv_ne_zero hd_dvd_f
      set w : F[X]ˣ := normUnit (f / d)
      set g : F[X] := normalize (f / d)
      have hg_eq_mul : g = (f / d) * (w : F[X]) := rfl
      have hg_mon : g.Monic := monic_normalize hfd0
      have hg_dvd : g ∣ f :=
        dvd_trans (normalize_associated (f / d)).dvd (EuclideanDomain.div_dvd_of_dvd hd_dvd_f)
      have hg_mem : g ∈ f.monicDivisors := (mem_monicDivisors hf).mpr ⟨hg_mon, hg_dvd⟩
      set q' := a / d
      set q := q' * (w : F[X])
      have hq_cop : IsCoprime q g := by
        have hbez : a * EuclideanDomain.gcdA a f + f * EuclideanDomain.gcdB a f = d :=
          (EuclideanDomain.gcd_eq_gcd_ab a f).symm
        have hbez' : d * (q' * EuclideanDomain.gcdA a f + (f / d) * EuclideanDomain.gcdB a f) =
            d * 1 := by
          calc
            d * (q' * EuclideanDomain.gcdA a f + (f / d) * EuclideanDomain.gcdB a f)
                = (d * (a / d)) * EuclideanDomain.gcdA a f +
                    (d * (f / d)) * EuclideanDomain.gcdB a f := by ring
            _ = a * EuclideanDomain.gcdA a f + f * EuclideanDomain.gcdB a f := by
                  rw [EuclideanDomain.mul_div_cancel' hd0 hd_dvd_a,
                    EuclideanDomain.mul_div_cancel' hd0 hd_dvd_f]
            _ = d * 1 := by rw [hbez, mul_one]
        have hcop_raw : q' * EuclideanDomain.gcdA a f + (f / d) * EuclideanDomain.gcdB a f = 1 :=
          mul_left_cancel₀ hd0 hbez'
        refine ⟨EuclideanDomain.gcdA a f * (w⁻¹ : F[X]ˣ),
          EuclideanDomain.gcdB a f * (w⁻¹ : F[X]ˣ), ?_⟩
        calc
          EuclideanDomain.gcdA a f * ↑w⁻¹ * q + EuclideanDomain.gcdB a f * ↑w⁻¹ * g
              = EuclideanDomain.gcdA a f * ↑w⁻¹ * (q' * ↑w) +
                  EuclideanDomain.gcdB a f * ↑w⁻¹ * ((f / d) * ↑w) := by rfl
          _ = q' * EuclideanDomain.gcdA a f * (↑w⁻¹ * ↑w) +
                (f / d) * EuclideanDomain.gcdB a f * (↑w⁻¹ * ↑w) := by ring
          _ = q' * EuclideanDomain.gcdA a f + (f / d) * EuclideanDomain.gcdB a f := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, mul_one]
          _ = 1 := hcop_raw
      have hunit_q : IsUnit (Ideal.Quotient.mk (Ideal.span {g}) q) :=
        isUnit_mk_iff_isCoprime.mpr hq_cop
      refine ⟨⟨⟨g, hg_mem⟩, hunit_q.unit⟩, ?_⟩
      change toQuotMap ⟨g, hg_mem⟩ hunit_q.unit = Ideal.Quotient.mk (Ideal.span {f}) a
      have hfg_mul : (f / g) * q = a := by
        apply mul_left_cancel₀ hg_mon.ne_zero
        calc
          g * ((f / g) * q) = (g * (f / g)) * q := by ring
          _ = f * q := by rw [EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd]
          _ = (d * (f / d)) * (q' * (w : F[X])) := by
                rw [EuclideanDomain.mul_div_cancel' hd0 hd_dvd_f]
          _ = ((f / d) * (w : F[X])) * (d * q') := by ring
          _ = g * a := by
                rw [← hg_eq_mul, EuclideanDomain.mul_div_cancel' hd0 hd_dvd_a]
      change toQuotMap ⟨g, hg_mem⟩ (Ideal.Quotient.mk (Ideal.span {g}) q) = _
      rw [toQuot_mk, hfg_mul]
  have hcard_eq : Nat.card (Σ g : D, (F[X] ⧸ Ideal.span {g.val})ˣ) =
      Nat.card (F[X] ⧸ Ideal.span {f}) :=
    Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)
  have hfin_fib : ∀ g : D, Finite (F[X] ⧸ Ideal.span {g.val})ˣ := fun g ↦
    have : Finite (F[X] ⧸ Ideal.span {g.val}) :=
      finite_quotient_span ((mem_monicDivisors hf).mp g.property).1.ne_zero
    inferInstance
  rw [Nat.card_sigma, natCard_quotient_span hf] at hcard_eq
  rw [← hcard_eq, ← Finset.sum_coe_sort f.monicDivisors]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact eulerTotient_of_ne_zero ((mem_monicDivisors hf).mp g.property).1.ne_zero

end MonicDivisors

section PolyOrder

variable {F : Type*} [Field F]

/-- The multiplicative order (or exponent) of a polynomial `f : F[X]`: the order of `X` in
`(F[X] ⧸ Ideal.span {f})` when `f ≠ 0` and `f.coeff 0 ≠ 0`, and `0` otherwise. -/
noncomputable def polyOrder (f : F[X]) : ℕ :=
  @ite ℕ (f = 0 ∨ f.coeff 0 = 0) (Classical.propDecidable _) 0
    (orderOf (Ideal.Quotient.mk (Ideal.span {f}) X))

/-- Unfolding identity for `PaperLib.Polynomial.polyOrder`. -/
theorem polyOrder_def (f : F[X]) :
    polyOrder f =
      @ite ℕ (f = 0 ∨ f.coeff 0 = 0) (Classical.propDecidable _) 0
        (orderOf (Ideal.Quotient.mk (Ideal.span {f}) X)) :=
  (rfl)

/-- Evaluation of `PaperLib.Polynomial.polyOrder` on a polynomial with nonzero constant term. -/
theorem polyOrder_of_ne_zero_of_coeff_zero_ne_zero {f : F[X]} (hf : f ≠ 0)
    (hf0 : f.coeff 0 ≠ 0) :
    polyOrder f = orderOf (Ideal.Quotient.mk (Ideal.span {f}) X) := by
  classical
  simp [polyOrder_def, hf, hf0]

/-- The multiplicative order of `0` is `0`. -/
@[simp]
theorem polyOrder_zero : polyOrder (0 : F[X]) = 0 := by
  classical
  simp [polyOrder_def]

/-- Any polynomial with zero constant term has multiplicative order `0`. -/
theorem polyOrder_of_coeff_zero_eq_zero {f : F[X]} (hf0 : f.coeff 0 = 0) :
    polyOrder f = 0 := by
  classical
  simp [polyOrder_def, hf0]

/-- The multiplicative order of `1` is `1`. -/
@[simp]
theorem polyOrder_one : polyOrder (1 : F[X]) = 1 := by
  rw [polyOrder_of_ne_zero_of_coeff_zero_ne_zero one_ne_zero (by simp)]
  have htop : Ideal.span {(1 : F[X])} = ⊤ := Ideal.span_singleton_one
  have : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  rw [Subsingleton.elim (Ideal.Quotient.mk (Ideal.span {(1 : F[X])}) X) 1, orderOf_one]

private lemma isUnit_mk_X {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) X) := by
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span {f}) (-f.divX * C (f.coeff 0)⁻¹)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  refine ⟨-C (f.coeff 0)⁻¹, ?_⟩
  have hdiv : f.divX * X + C (f.coeff 0) = f := divX_mul_X_add f
  calc
    X * (-f.divX * C (f.coeff 0)⁻¹) - 1
        = -(f.divX * X) * C (f.coeff 0)⁻¹ - C (f.coeff 0 * (f.coeff 0)⁻¹) := by
            rw [mul_inv_cancel₀ hf0, map_one]; ring
    _ = -(f.divX * X + C (f.coeff 0)) * C (f.coeff 0)⁻¹ := by
          rw [map_mul]; ring
    _ = f * -C (f.coeff 0)⁻¹ := by rw [hdiv]; ring

/-- **Period Divisibility Characterization**: for `f ≠ 0` with `f.coeff 0 ≠ 0`, `f ∣ X ^ r - 1`
if and only if `polyOrder f ∣ r`. -/
theorem dvd_X_pow_sub_one_iff_polyOrder_dvd {f : F[X]} (hf : f ≠ 0) (hf0 : f.coeff 0 ≠ 0)
    (r : ℕ) : f ∣ X ^ r - 1 ↔ polyOrder f ∣ r := by
  rw [polyOrder_of_ne_zero_of_coeff_zero_ne_zero hf hf0, orderOf_dvd_iff_pow_eq_one,
    ← map_pow, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton]

/-- Every polynomial `f : F[X]` divides `X ^ polyOrder f - 1`. -/
theorem dvd_X_pow_polyOrder_sub_one (f : F[X]) : f ∣ X ^ polyOrder f - 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne (f.coeff 0) 0 with hf0 | hf0
  · simp [polyOrder_of_coeff_zero_eq_zero hf0]
  exact (dvd_X_pow_sub_one_iff_polyOrder_dvd hf hf0 (polyOrder f)).mpr dvd_rfl

/-- Associated polynomials have equal multiplicative order. -/
theorem polyOrder_of_associated {f g : F[X]} (h : Associated f g) :
    polyOrder f = polyOrder g := by
  rcases eq_or_ne f 0 with rfl | hf
  · obtain rfl := associated_zero_iff.mp h.symm
    rfl
  · have hg : g ≠ 0 := fun h0 ↦ hf (associated_zero_iff.mp (h0 ▸ h))
    have hc_iff : f.coeff 0 = 0 ↔ g.coeff 0 = 0 := by
      obtain ⟨u, hu⟩ := h
      obtain ⟨c, hc0, hcu⟩ := isUnit_iff.mp u.isUnit
      have hcoeff : g.coeff 0 = f.coeff 0 * c := by
        rw [← hu, ← hcu, mul_coeff_zero, coeff_C_zero]
      rw [hcoeff, mul_eq_zero]
      exact ⟨fun h0 ↦ Or.inl h0, fun h0 ↦ h0.resolve_right hc0.ne_zero⟩
    rcases eq_or_ne (f.coeff 0) 0 with hf0 | hf0
    · rw [polyOrder_of_coeff_zero_eq_zero hf0,
        polyOrder_of_coeff_zero_eq_zero (hc_iff.mp hf0)]
    · have hg0 : g.coeff 0 ≠ 0 := mt hc_iff.mpr hf0
      refine Nat.dvd_antisymm ?_ ?_
      · exact (dvd_X_pow_sub_one_iff_polyOrder_dvd hf hf0 (polyOrder g)).mp
          (h.dvd_iff_dvd_left.mpr (dvd_X_pow_polyOrder_sub_one g))
      · exact (dvd_X_pow_sub_one_iff_polyOrder_dvd hg hg0 (polyOrder f)).mp
          (h.dvd_iff_dvd_left.mp (dvd_X_pow_polyOrder_sub_one f))

/-- For `f ≠ 0` with `f.coeff 0 ≠ 0`, `polyOrder f` divides `eulerTotient f`. -/
theorem polyOrder_dvd_eulerTotient {f : F[X]} (hf : f ≠ 0) (hf0 : f.coeff 0 ≠ 0) :
    polyOrder f ∣ eulerTotient f := by
  rw [polyOrder_of_ne_zero_of_coeff_zero_ne_zero hf hf0, eulerTotient_of_ne_zero hf]
  obtain ⟨u, hu⟩ := isUnit_mk_X hf0
  rw [← hu, orderOf_units]
  exact orderOf_dvd_natCard u

end PolyOrder

section PolyOrderFinite

variable {F : Type*} [Field F] [Finite F]

/-- Every polynomial with nonzero constant term over a finite field has strictly positive
multiplicative order. -/
theorem polyOrder_pos {f : F[X]} (hf : f ≠ 0) (hf0 : f.coeff 0 ≠ 0) : 0 < polyOrder f := by
  rw [polyOrder_of_ne_zero_of_coeff_zero_ne_zero hf hf0]
  have : Finite (F[X] ⧸ Ideal.span {f}) := finite_quotient_span hf
  obtain ⟨u, hu⟩ := isUnit_mk_X hf0
  rw [← hu, orderOf_units]
  exact orderOf_pos u

/-- **Least Positive Exponent Characterization**: for `f ≠ 0` with `f.coeff 0 ≠ 0` over a finite
field, `polyOrder f` equals `sInf {r : ℕ | 0 < r ∧ f ∣ X ^ r - 1}`. -/
theorem polyOrder_eq_sInf {f : F[X]} (hf : f ≠ 0) (hf0 : f.coeff 0 ≠ 0) :
    polyOrder f = sInf {r : ℕ | 0 < r ∧ f ∣ X ^ r - 1} := by
  have hmem : polyOrder f ∈ {r : ℕ | 0 < r ∧ f ∣ X ^ r - 1} :=
    ⟨polyOrder_pos hf hf0, dvd_X_pow_polyOrder_sub_one f⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  refine le_csInf ⟨polyOrder f, hmem⟩ fun r hr ↦ ?_
  exact Nat.le_of_dvd hr.1 ((dvd_X_pow_sub_one_iff_polyOrder_dvd hf hf0 r).mp hr.2)

end PolyOrderFinite

section Witnesses

private lemma irreducible_X_sq_add_X_add_one_zmod_two :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hdeg : p.natDegree = 2 := by
    rw [show p = X ^ 2 + (X + 1) by ring]
    compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [hdeg]
    decide
  · have hx01 : x = 0 ∨ x = 1 := by
      fin_cases x <;> [left; right] <;> rfl
    rcases hx01 with rfl | rfl <;>
    · rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
      revert hx; decide

/-- Positive witness over `ZMod 2`: the linear polynomial `X - 1` has Euler totient `1`. -/
theorem eulerTotient_X_sub_one_zmod_two :
    eulerTotient (X - 1 : (ZMod 2)[X]) = 1 := by
  have h := eulerTotient_X_sub_C (1 : ZMod 2)
  simpa using h

/-- Positive witness over `ZMod 2`: the irreducible quadratic `X ^ 2 + X + 1` has Euler totient
`3`. -/
theorem eulerTotient_X_sq_add_X_add_one_zmod_two :
    eulerTotient (X ^ 2 + X + 1 : (ZMod 2)[X]) = 3 := by
  have hirr := irreducible_X_sq_add_X_add_one_zmod_two
  have h := eulerTotient_irreducible_pow hirr (le_refl 1)
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) by ring]
    compute_degree!
  rw [hdeg, Nat.card_zmod] at h
  simpa using h

/-- Positive witness over `ZMod 2`: the irreducible quadratic `X ^ 2 + X + 1` has multiplicative
order `3`. -/
theorem polyOrder_X_sq_add_X_add_one_zmod_two :
    polyOrder (X ^ 2 + X + 1 : (ZMod 2)[X]) = 3 := by
  set p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hp0 : p ≠ 0 := irreducible_X_sq_add_X_add_one_zmod_two.ne_zero
  have hpc0 : p.coeff 0 ≠ 0 := by simp [p]
  have hdvd3 : p ∣ X ^ 3 - 1 := ⟨X - 1, by simp only [p]; ring⟩
  have hord_dvd : polyOrder p ∣ 3 :=
    (dvd_X_pow_sub_one_iff_polyOrder_dvd hp0 hpc0 3).mp hdvd3
  have hne1 : polyOrder p ≠ 1 := by
    intro h1
    have hdvd1 := dvd_X_pow_polyOrder_sub_one p
    rw [h1, pow_one] at hdvd1
    have hdeg_le := natDegree_le_of_dvd hdvd1 (X_sub_C_ne_zero 1)
    have hdeg_p : p.natDegree = 2 := by
      rw [show p = X ^ 2 + (X + 1) by ring]
      compute_degree!
    have hdeg_x : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ZMod 2)
    rw [hdeg_p, hdeg_x] at hdeg_le
    omega
  rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd with h1 | h3
  · exact (hne1 h1).elim
  · exact h3

/-- Negative witness over `ZMod 2`: `X` has zero constant term, so its multiplicative order is
`0`. -/
theorem polyOrder_X_zmod_two : polyOrder (X : (ZMod 2)[X]) = 0 :=
  polyOrder_of_coeff_zero_eq_zero coeff_X_zero

end Witnesses

end PaperLib.Polynomial
