module

public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Basic
public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Totient

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Structural Theory of $r$-Primitive, $k$-Normal, $m$-Free, and $g$-Free Elements over Finite Fields

This module develops the multiplicative, additive-Frobenius, and polynomial-normality structure
theory over finite fields:

1. **$r$-Primitive Elements (`PaperLib.FiniteField.IsRPrimitive`)**: elements $\alpha \in E^\times$
   of multiplicative order $(|E| - 1)/r$ for $r \mid |E| - 1$, with $1$-primitive, inversion,
   coprime-order multiplication, and extension-field transfer characterizations.
2. **$k$-Normal Elements (`PaperLib.FiniteField.IsKNormal`)**: elements $\alpha \in E$ with
   $k \le [E : F]$ and $\deg(\mathrm{fqOrder}_F(\alpha)) = [E : F] - k$, with $0$-normal
   equivalence to normal elements, Krylov-dimension characterization, tower transfer, inversion in
   the $(n - 1)$-normal and degree-$2$ cases, coprime-order additivity, and trace vanishing away
   from $X - 1$.
3. **Multiplicatively $m$-Free and Additively $g$-Free Elements (`PaperLib.FiniteField.IsMFree`,
   `PaperLib.FiniteField.IsGFree`)**: freeness predicates characterizing non-power and
   non-Frobenius-image elements relative to a modulus $m \mid |E| - 1$ or $M \mid X^{[E:F]} - 1$.
4. **Degree-Order Bridge**:
   `(minpoly F α).natDegree = PaperLib.Polynomial.polyOrder (PaperLib.FiniteField.fqOrder F α)`.
5. **Polynomial $k$-Normality and Normal Polynomials (`PaperLib.Polynomial.IsKNormal`,
   `PaperLib.Polynomial.IsNormalPoly`)**: monic irreducible polynomials whose roots in
   `AdjoinRoot f` or any degree-matching extension are $k$-normal (respectively normal), together
   with the `fqOrder F f = X ^ m - 1` characterization of normal polynomials.
6. **Non-Vacuity and Separation Witnesses**: concrete positive and negative witnesses over `ZMod 2`
   and `GaloisField 2 2`.

## Main declarations

* `PaperLib.FiniteField.IsRPrimitive`, `PaperLib.FiniteField.isRPrimitive_one_iff`,
  `PaperLib.FiniteField.isRPrimitive_inv_iff`, `PaperLib.FiniteField.isRPrimitive_mul_of_coprime`,
  `PaperLib.FiniteField.isRPrimitive_algebraMap_iff`: $r$-primitive elements and transfer laws.
* `PaperLib.FiniteField.IsKNormal`, `PaperLib.FiniteField.isKNormal_zero_iff`,
  `PaperLib.FiniteField.isKNormal_iff_finrank_krylovSubmodule`,
  `PaperLib.FiniteField.isKNormal_algebraMap_iff`, `PaperLib.FiniteField.IsKNormal.inv_of_sub_one`,
  `PaperLib.FiniteField.IsKNormal.inv_of_finrank_eq_two`,
  `PaperLib.FiniteField.IsKNormal.inv_of_finrank_eq_two_one`,
  `PaperLib.FiniteField.IsKNormal.add_of_isCoprime`,
  `PaperLib.FiniteField.trace_eq_zero_of_not_X_sub_one_dvd_fqOrder`: $k$-normality, inversion,
  and trace.
* `PaperLib.FiniteField.IsMFree`, `PaperLib.FiniteField.IsGFree`: multiplicative and additive
  freeness predicates.
* `PaperLib.FiniteField.natDegree_minpoly_eq_polyOrder_fqOrder`: minimal-polynomial degree bridge.
* `PaperLib.Polynomial.IsKNormal`, `PaperLib.Polynomial.isKNormal_iff_adjoinRoot`,
  `PaperLib.Polynomial.isKNormal_iff_root`, `PaperLib.Polynomial.IsNormalPoly`,
  `PaperLib.Polynomial.isNormalPoly_iff_fqOrder_eq`: polynomial $k$-normality.
* Concrete positive and negative witnesses over `ZMod 2` and `GaloisField 2 2`.

## References

* Maithri K., Vadiraja Bhatta G. R., Indira K. P., Prasanna Poojary, *On \(\mathbb{F}_q\)-Order
  of Polynomials and Properties of \(r\)-Primitive and \(k\)-Normal Elements over Finite
  Fields*, arXiv:2601.09201 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField

/-! ### 1. $r$-Primitive Elements -/

section RPrimitive

variable {E : Type*} [Field E]

/-- An element `α : E` of a finite field `E` is `r`-primitive if `α ≠ 0`, `r ∣ Nat.card E - 1`,
and `orderOf α = (Nat.card E - 1) / r`. -/
def IsRPrimitive (r : ℕ) (α : E) : Prop :=
  α ≠ 0 ∧ r ∣ Nat.card E - 1 ∧ orderOf α = (Nat.card E - 1) / r

/-- Unfolding identity for `PaperLib.FiniteField.IsRPrimitive`. -/
theorem isRPrimitive_def (r : ℕ) (α : E) :
    IsRPrimitive r α = (α ≠ 0 ∧ r ∣ Nat.card E - 1 ∧ orderOf α = (Nat.card E - 1) / r) := by
  rfl

/-- Characterization of `PaperLib.FiniteField.IsRPrimitive`. -/
@[grind =]
theorem isRPrimitive_iff {r : ℕ} {α : E} :
    IsRPrimitive r α ↔ α ≠ 0 ∧ r ∣ Nat.card E - 1 ∧ orderOf α = (Nat.card E - 1) / r := by
  rw [isRPrimitive_def]

/-- An element `α : E` is `1`-primitive if and only if it is nonzero and has order
`Nat.card E - 1` (i.e., generates `Eˣ`). -/
theorem isRPrimitive_one_iff {α : E} :
    IsRPrimitive 1 α ↔ α ≠ 0 ∧ orderOf α = Nat.card E - 1 := by
  simp [isRPrimitive_iff]

/-- Inversion preserves `r`-primitivity on `E`. -/
theorem isRPrimitive_inv_iff {r : ℕ} {α : E} :
    IsRPrimitive r α⁻¹ ↔ IsRPrimitive r α := by
  simp only [isRPrimitive_iff, ne_eq, inv_eq_zero]
  by_cases hα : α = 0
  · simp [hα]
  · simp only [hα, not_false_eq_true, true_and]
    let u : Eˣ := Units.mk0 α hα
    have hinv : (u⁻¹ : Eˣ).val = α⁻¹ := rfl
    have hord : orderOf α⁻¹ = orderOf α := by
      rw [← hinv, orderOf_units, orderOf_inv, ← orderOf_units]
      rfl
    rw [hord]

/-- If `a` is `r₁`-primitive, `b` is `r₂`-primitive, and their orders
`(Nat.card E - 1) / r₁` and `(Nat.card E - 1) / r₂` are coprime, then `a * b` is
`Nat.gcd r₁ r₂`-primitive. -/
theorem isRPrimitive_mul_of_coprime {r₁ r₂ : ℕ} {a b : E}
    (ha : IsRPrimitive r₁ a) (hb : IsRPrimitive r₂ b)
    (hcop : Nat.Coprime ((Nat.card E - 1) / r₁) ((Nat.card E - 1) / r₂)) :
    IsRPrimitive (Nat.gcd r₁ r₂) (a * b) := by
  rcases (isRPrimitive_iff).mp ha with ⟨ha0, hr₁, hord_a⟩
  rcases (isRPrimitive_iff).mp hb with ⟨hb0, hr₂, hord_b⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hgcd_dvd : Nat.gcd r₁ r₂ ∣ Nat.card E - 1 := (Nat.gcd_dvd_left r₁ r₂).trans hr₁
  refine (isRPrimitive_iff).mpr ⟨hab0, hgcd_dvd, ?_⟩
  have hord_mul : orderOf (a * b) = orderOf a * orderOf b :=
    (Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime (hord_a ▸ hord_b ▸ hcop)
  rw [hord_mul, hord_a, hord_b]
  set N := Nat.card E - 1
  have hlcm : Nat.lcm (N / r₁) (N / r₂) = N / Nat.gcd r₁ r₂ :=
    Nat.div_lcm_eq_div_gcd hr₁ hr₂
  rw [← hcop.lcm_eq_mul, hlcm]

/-- Extension transfer for `r`-primitivity: for an extension `E₂ / E₁` of finite fields, `α : E₁`
is `r`-primitive in `E₁` if and only if `algebraMap E₁ E₂ α` is
`((Nat.card E₂ - 1) / (Nat.card E₁ - 1)) * r`-primitive in `E₂`. -/
theorem isRPrimitive_algebraMap_iff {E₁ E₂ : Type*} [Field E₁] [Finite E₁] [Field E₂] [Finite E₂]
    [Algebra E₁ E₂] {r : ℕ} {α : E₁} :
    IsRPrimitive r α ↔
      IsRPrimitive (((Nat.card E₂ - 1) / (Nat.card E₁ - 1)) * r) (algebraMap E₁ E₂ α) := by
  have hdvd_card : Nat.card E₁ - 1 ∣ Nat.card E₂ - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := E₁) (V := E₂)]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card E₁) 1 (Module.finrank E₁ E₂)
  set c := (Nat.card E₂ - 1) / (Nat.card E₁ - 1)
  have hc_pos : 0 < c := by
    have h1 : 0 < Nat.card E₁ - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    have h2 : 0 < Nat.card E₂ - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    exact Nat.div_pos (Nat.le_of_dvd h2 hdvd_card) h1
  have hmul_c : c * (Nat.card E₁ - 1) = Nat.card E₂ - 1 :=
    Nat.div_mul_cancel hdvd_card
  have hord_map : orderOf (algebraMap E₁ E₂ α) = orderOf α :=
    orderOf_injective (algebraMap E₁ E₂).toMonoidHom (algebraMap E₁ E₂).injective α
  simp only [isRPrimitive_iff, ne_eq, map_eq_zero, hord_map]
  have hdvd_iff : r ∣ Nat.card E₁ - 1 ↔ c * r ∣ Nat.card E₂ - 1 := by
    conv_rhs => rw [← hmul_c]
    exact (mul_dvd_mul_iff_left hc_pos.ne').symm
  have hdiv_eq : (Nat.card E₂ - 1) / (c * r) = (Nat.card E₁ - 1) / r := by
    conv_lhs => rw [← hmul_c]
    exact Nat.mul_div_mul_left (Nat.card E₁ - 1) r hc_pos
  rw [hdvd_iff, hdiv_eq]
end RPrimitive
/-! ### 2. $k$-Normal Elements -/
section KNormal
variable (F : Type*) {E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]

/-- An element `α : E` of a finite extension `E / F` of finite fields is `k`-normal over `F`
if `k ≤ Module.finrank F E` and `(fqOrder F α).natDegree = Module.finrank F E - k`. -/
def IsKNormal (k : ℕ) (α : E) : Prop :=
  k ≤ Module.finrank F E ∧ (fqOrder F α).natDegree = Module.finrank F E - k

/-- Unfolding identity for `PaperLib.FiniteField.IsKNormal`. -/
theorem isKNormal_def (k : ℕ) (α : E) :
    IsKNormal F k α =
      (k ≤ Module.finrank F E ∧ (fqOrder F α).natDegree = Module.finrank F E - k) := by
  rfl

/-- Characterization of `PaperLib.FiniteField.IsKNormal`. -/
@[simp, grind =]
theorem isKNormal_iff {k : ℕ} {α : E} :
    IsKNormal F k α ↔
      k ≤ Module.finrank F E ∧ (fqOrder F α).natDegree = Module.finrank F E - k := by
  rw [isKNormal_def]

/-- Tower transfer for `k`-normality: in a tower `F → E₁ → E₂` of finite fields with
`k ≤ Module.finrank F E₁`, `α : E₁` is `k`-normal over `F` in `E₁` if and only if
`algebraMap E₁ E₂ α` is `(Module.finrank F E₂ - Module.finrank F E₁ + k)`-normal over `F` in `E₂`.
-/
theorem isKNormal_algebraMap_iff {E₁ E₂ : Type*} [Field E₁] [Finite E₁] [Field E₂] [Finite E₂]
    [Algebra F E₁] [Algebra F E₂] [Algebra E₁ E₂] [IsScalarTower F E₁ E₂]
    {k : ℕ} (hk : k ≤ Module.finrank F E₁) (α : E₁) :
    IsKNormal F k α ↔
      IsKNormal F (Module.finrank F E₂ - Module.finrank F E₁ + k) (algebraMap E₁ E₂ α) := by
  have _hfin1 : FiniteDimensional F E₁ := Module.Finite.of_finite
  have _hfin2 : FiniteDimensional F E₂ := Module.Finite.of_finite
  have _hfin12 : FiniteDimensional E₁ E₂ := Module.Finite.of_finite
  have hle : Module.finrank F E₁ ≤ Module.finrank F E₂ := by
    rw [← Module.finrank_mul_finrank F E₁ E₂]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hord : fqOrder F (algebraMap E₁ E₂ α) = fqOrder F α :=
    fqOrder_map_of_injective (IsScalarTower.toAlgHom F E₁ E₂)
      (algebraMap E₁ E₂).injective α
  rw [isKNormal_iff, isKNormal_iff, hord]
  have hbound :
      Module.finrank F E₂ - Module.finrank F E₁ + k ≤ Module.finrank F E₂ := by omega
  have hsub :
      Module.finrank F E₂ - (Module.finrank F E₂ - Module.finrank F E₁ + k) =
        Module.finrank F E₁ - k := by omega
  rw [hsub]
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨hbound, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hk, hd⟩⟩

variable {F}

/-- For a nonzero element `α : E`, `(Module.finrank F E - 1)`-normality is preserved under
inversion. -/
theorem IsKNormal.inv_of_sub_one [Finite E] {α : E} (hα0 : α ≠ 0)
    (hα : IsKNormal F (Module.finrank F E - 1) α) :
    IsKNormal F (Module.finrank F E - 1) α⁻¹ := by
  let _ := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hn_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hdeg : (fqOrder F α).natDegree = 1 := by
    have h := (isKNormal_iff F).mp hα
    omega
  have hmon : (fqOrder F α).Monic := fqOrder_monic (F := F) α
  have hf_eq : fqOrder F α = X - C (-(fqOrder F α).coeff 0) := by
    rw [eq_X_add_C_of_natDegree_le_one hdeg.le, ← hdeg, hmon.coeff_natDegree]
    simp [sub_eq_add_neg]
  set c : F := -(fqOrder F α).coeff 0
  have _hc0 : c ≠ 0 := by
    intro hc
    have hX : fqOrder F α = X := by simpa [c, hc] using hf_eq
    have hq : Polynomial.aeval (frobeniusLinearMap F E) (X : F[X]) α = 0 := by
      have hae := aeval_frobeniusLinearMap_fqOrder (F := F) α
      rwa [hX] at hae
    rw [aeval_X, frobeniusLinearMap_apply] at hq
    exact pow_ne_zero (Fintype.card F) hα0 hq
  have hpow : α ^ Fintype.card F = c • α := by
    have hae := aeval_frobeniusLinearMap_fqOrder (F := F) α
    rw [hf_eq, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, frobeniusLinearMap_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hae
    exact hae
  have hpow_inv : α⁻¹ ^ Fintype.card F = c⁻¹ • α⁻¹ := by
    rw [inv_pow, hpow, Algebra.smul_def, mul_inv, ← map_inv₀ (algebraMap F E) c,
      ← Algebra.smul_def]
  have hinv_dvd : fqOrder F α⁻¹ ∣ X - C c⁻¹ := by
    rw [fqOrder_dvd_iff, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, frobeniusLinearMap_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, hpow_inv, sub_self]
  have hinv_ne_one : fqOrder F α⁻¹ ≠ 1 := by
    intro h1
    have h0 : α⁻¹ = 0 := by
      have hae := aeval_frobeniusLinearMap_fqOrder (F := F) α⁻¹
      rwa [h1, map_one, one_apply_eq_self] at hae
    exact hα0 (inv_eq_zero.mp h0)
  have hinv_pos : 0 < (fqOrder F α⁻¹).natDegree := by
    by_contra h0
    have hle : (fqOrder F α⁻¹).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact hinv_ne_one ((fqOrder_monic (F := F) α⁻¹).natDegree_eq_zero.mp hle)
  have hinv_le : (fqOrder F α⁻¹).natDegree ≤ 1 := by
    have h1 := natDegree_le_of_dvd hinv_dvd (X_sub_C_ne_zero c⁻¹)
    simpa [natDegree_X_sub_C] using h1
  refine (isKNormal_iff F).mpr ⟨Nat.sub_le _ _, ?_⟩
  omega

/-- In a quadratic extension `E / F`, `0`-normality is preserved under inversion. -/
theorem IsKNormal.inv_of_finrank_eq_two [Finite E] (hn : Module.finrank F E = 2) {α : E}
    (hα : IsKNormal F 0 α) : IsKNormal F 0 α⁻¹ := by
  let _ := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hα0 : α ≠ 0 := by
    rintro rfl
    have hdeg := ((isKNormal_iff F).mp hα).2
    rw [fqOrder_zero, natDegree_one, hn] at hdeg
    omega
  have hinv_not_sub_one : ¬ IsKNormal F 1 α⁻¹ := by
    intro h1
    have h1' : IsKNormal F (Module.finrank F E - 1) α⁻¹ := by simpa [hn] using h1
    have hα_sub := h1'.inv_of_sub_one (inv_ne_zero hα0)
    rw [inv_inv] at hα_sub
    have hdeg0 := ((isKNormal_iff F).mp hα).2
    have hdeg1 := ((isKNormal_iff F).mp hα_sub).2
    rw [hn] at hdeg0 hdeg1
    omega
  have hdeg_pos : 0 < (fqOrder F α⁻¹).natDegree := by
    by_contra h0
    have hle : (fqOrder F α⁻¹).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := (fqOrder_monic (F := F) α⁻¹).natDegree_eq_zero.mp hle
    have hae := aeval_frobeniusLinearMap_fqOrder (F := F) α⁻¹
    rw [h1, map_one, one_apply_eq_self] at hae
    exact hα0 (inv_eq_zero.mp hae)
  have hdeg_le : (fqOrder F α⁻¹).natDegree ≤ 2 := by
    have h2 : (fqOrder F α⁻¹).natDegree ≤ (X ^ Module.finrank F E - 1 : F[X]).natDegree :=
      natDegree_le_of_dvd (fqOrder_dvd_X_pow_finrank_sub_one α⁻¹)
        (X_pow_sub_C_ne_zero Module.finrank_pos 1)
    rw [show (X ^ Module.finrank F E - 1 : F[X]).natDegree = Module.finrank F E by
      simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F), hn] at h2
    exact h2
  have hdeg_eq : (fqOrder F α⁻¹).natDegree = 2 := by
    by_contra hne
    have h1 : (fqOrder F α⁻¹).natDegree = 1 := by omega
    exact hinv_not_sub_one ((isKNormal_iff F).mpr ⟨by omega, by rw [hn, h1]⟩)
  exact (isKNormal_iff F).mpr ⟨Nat.zero_le _, by rw [hn, Nat.sub_zero, hdeg_eq]⟩

/-- In a quadratic extension `E / F`, `1`-normality is preserved under inversion. -/
theorem IsKNormal.inv_of_finrank_eq_two_one [Finite E] (hn : Module.finrank F E = 2) {α : E}
    (hα : IsKNormal F 1 α) : IsKNormal F 1 α⁻¹ := by
  by_cases hα0 : α = 0
  · subst hα0
    simpa using hα
  · have hα' : IsKNormal F (Module.finrank F E - 1) α := by simpa [hn] using hα
    simpa [hn] using hα'.inv_of_sub_one hα0

/-- Coprime additivity of `k`-normality: if `fqOrder F α` and `fqOrder F β` are coprime, `α` is
`k₁`-normal, and `β` is `k₂`-normal, then `α + β` is `(k₁ + k₂ - Module.finrank F E)`-normal. -/
theorem IsKNormal.add_of_isCoprime [Finite E] {k₁ k₂ : ℕ} {α β : E}
    (hcop : IsCoprime (fqOrder F α) (fqOrder F β))
    (hα : IsKNormal F k₁ α) (hβ : IsKNormal F k₂ β) :
    IsKNormal F (k₁ + k₂ - Module.finrank F E) (α + β) := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rcases (isKNormal_iff F).mp hα with ⟨hk₁, hd₁⟩
  rcases (isKNormal_iff F).mp hβ with ⟨hk₂, hd₂⟩
  have hsum : fqOrder F (α + β) = fqOrder F α * fqOrder F β :=
    fqOrder_add_of_isCoprime hcop
  have hdeg_sum : (fqOrder F (α + β)).natDegree =
      (fqOrder F α).natDegree + (fqOrder F β).natDegree := by
    rw [hsum]
    exact (fqOrder_monic (F := F) α).natDegree_mul' (fqOrder_monic (F := F) β).ne_zero
  have hdeg_le : (fqOrder F (α + β)).natDegree ≤ Module.finrank F E := by
    have hle := natDegree_le_of_dvd (fqOrder_dvd_X_pow_finrank_sub_one (F := F) (α + β))
      (X_pow_sub_C_ne_zero Module.finrank_pos 1)
    rwa [show (X ^ Module.finrank F E - 1 : F[X]).natDegree = Module.finrank F E by
      simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)] at hle
  refine (isKNormal_iff F).mpr ⟨by omega, ?_⟩
  omega

/-- If `X - 1` does not divide `fqOrder F α`, then `Algebra.trace F E α = 0`. -/
theorem trace_eq_zero_of_not_X_sub_one_dvd_fqOrder [Finite E] {α : E}
    (hndvd : ¬ (X - 1 ∣ fqOrder F α)) : Algebra.trace F E α = 0 := by
  let _ := Fintype.ofFinite F
  have hirr : Irreducible (X - 1 : F[X]) := by
    simpa using irreducible_X_sub_C (1 : F)
  have hcop : IsCoprime (X - 1 : F[X]) (fqOrder F α) :=
    (hirr.isCoprime_or_dvd (fqOrder F α)).resolve_right hndvd
  have hdvd_prod : fqOrder F α ∣ (X - 1) * Polynomial.tracePoly F (Module.finrank F E) := by
    rw [Polynomial.X_sub_one_mul_tracePoly]
    exact fqOrder_dvd_X_pow_finrank_sub_one α
  have hdvd_tr : fqOrder F α ∣ Polynomial.tracePoly F (Module.finrank F E) :=
    hcop.symm.dvd_of_dvd_mul_left hdvd_prod
  have hae := fqOrder_dvd_iff.mp hdvd_tr
  rw [aeval_frobeniusLinearMap_tracePoly_eq_algebraMap_trace] at hae
  exact (algebraMap F E).injective (hae.trans (map_zero (algebraMap F E)).symm)

end KNormal

section KNormalFintype

variable (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- An element `α : E` is `0`-normal over `F` if and only if it is a normal element of `E / F`. -/
theorem isKNormal_zero_iff {α : E} :
    IsKNormal F 0 α ↔ IsNormalElement F α := by
  rw [isKNormal_iff, Nat.sub_zero, ← fqOrder_eq_X_pow_finrank_sub_one_iff]
  constructor
  · rintro ⟨_, hdeg⟩
    have : FiniteDimensional F E := Module.Finite.of_finite
    have hmon_L : (fqOrder F α).Monic := fqOrder_monic (F := F) α
    have hmon_R : (X ^ Module.finrank F E - 1 : F[X]).Monic :=
      monic_X_pow_sub_one Module.finrank_pos.ne'
    have hdeg_R : (X ^ Module.finrank F E - 1 : F[X]).natDegree = Module.finrank F E := by
      simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)
    exact (eq_of_monic_of_dvd_of_natDegree_le hmon_L hmon_R
      (fqOrder_dvd_X_pow_finrank_sub_one α) (by rw [hdeg_R]; exact hdeg.ge)).symm
  · intro heq
    refine ⟨Nat.zero_le _, ?_⟩
    rw [heq]
    simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)

/-- `k`-normality in terms of the `F`-dimension of the Frobenius Krylov submodule. -/
theorem isKNormal_iff_finrank_krylovSubmodule {k : ℕ} {α : E} :
    IsKNormal F k α ↔
      k ≤ Module.finrank F E ∧
        Module.finrank F ((frobeniusLinearMap F E).krylovSubmodule α) = Module.finrank F E - k := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [isKNormal_iff, natDegree_fqOrder_eq_finrank_krylovSubmodule]

end KNormalFintype

/-! ### 3. Multiplicatively $m$-Free and Additively $g$-Free Predicates -/

section FreePredicates

variable {E : Type*} [Field E]

/-- An element `α : E` is multiplicatively `m`-free if `α ≠ 0`, `m ∣ Nat.card E - 1`, and for
every divisor `d ∣ m` and `β : E`, `β ^ d = α` implies `d = 1`. -/
def IsMFree (m : ℕ) (α : E) : Prop :=
  α ≠ 0 ∧ m ∣ Nat.card E - 1 ∧ ∀ d : ℕ, d ∣ m → ∀ β : E, β ^ d = α → d = 1

/-- Unfolding identity for `PaperLib.FiniteField.IsMFree`. -/
theorem isMFree_def (m : ℕ) (α : E) :
    IsMFree m α =
      (α ≠ 0 ∧ m ∣ Nat.card E - 1 ∧ ∀ d : ℕ, d ∣ m → ∀ β : E, β ^ d = α → d = 1) := by
  rfl

/-- Characterization of `PaperLib.FiniteField.IsMFree`. -/
@[grind =]
theorem isMFree_iff {m : ℕ} {α : E} :
    IsMFree m α ↔ α ≠ 0 ∧ m ∣ Nat.card E - 1 ∧ ∀ d : ℕ, d ∣ m → ∀ β : E, β ^ d = α → d = 1 := by
  rw [isMFree_def]

variable (F : Type*) [Field F] [Finite F] [Algebra F E]

/-- An element `α : E` is additively `M`-free (or `g`-free) over `F` if `M ∣ X ^ [E : F] - 1`
and for every monic divisor `h ∣ M` and `β : E`, `h(φ)(β) = α` implies `h = 1`. -/
def IsGFree (M : F[X]) (α : E) : Prop :=
  M ∣ X ^ Module.finrank F E - 1 ∧
    ∀ h : F[X], h.Monic → h ∣ M → ∀ β : E,
      (let _ := Fintype.ofFinite F; Polynomial.aeval (frobeniusLinearMap F E) h β = α) → h = 1

/-- Unfolding identity for `PaperLib.FiniteField.IsGFree`. -/
theorem isGFree_def (M : F[X]) (α : E) :
    IsGFree F M α =
      (M ∣ X ^ Module.finrank F E - 1 ∧
        ∀ h : F[X], h.Monic → h ∣ M → ∀ β : E,
          (let _ := Fintype.ofFinite F; Polynomial.aeval (frobeniusLinearMap F E) h β = α) →
            h = 1) := by
  rfl

/-- Characterization of `PaperLib.FiniteField.IsGFree`. -/
@[grind =]
theorem isGFree_iff {M : F[X]} {α : E} :
    IsGFree F M α ↔
      M ∣ X ^ Module.finrank F E - 1 ∧
        ∀ h : F[X], h.Monic → h ∣ M → ∀ β : E,
          (let _ := Fintype.ofFinite F; Polynomial.aeval (frobeniusLinearMap F E) h β = α) →
            h = 1 := by
  rw [isGFree_def]

end FreePredicates

/-! ### 4. Minimal Polynomial Degree vs. Polynomial Order of Frobenius Order -/

section DegreeOrderBridge

variable (F : Type*) {E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- Over a finite field `F`, the degree of the minimal polynomial of `α : E` equals the
multiplicative polynomial order of its Frobenius order `fqOrder F α`. -/
theorem natDegree_minpoly_eq_polyOrder_fqOrder (α : E) :
    (minpoly F α).natDegree = PaperLib.Polynomial.polyOrder (fqOrder F α) := by
  let _ := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  set f := fqOrder F α
  have hf_mon : f.Monic := fqOrder_monic (F := F) α
  rcases eq_or_ne α 0 with rfl | hα0
  · simp [f]
  · have hf0 : f ≠ 0 := hf_mon.ne_zero
    have hf_const : f.coeff 0 ≠ 0 := by
      intro hc0
      have hX_dvd : X ∣ f := X_dvd_iff.mpr hc0
      have hdvd_big : X - C (0 : F) ∣ X ^ Module.finrank F E - 1 := by
        simpa using hX_dvd.trans (fqOrder_dvd_X_pow_finrank_sub_one (F := F) α)
      have h0_root : eval (0 : F) (X ^ Module.finrank F E - 1) = 0 :=
        dvd_iff_isRoot.mp hdvd_big
      have hn : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
      simp [hn] at h0_root
    have hfix : ∀ r : ℕ, f ∣ X ^ r - 1 ↔ α ^ (Nat.card F ^ r) = α := by
      intro r
      rw [fqOrder_dvd_iff, map_sub, aeval_X_pow, map_one, LinearMap.sub_apply,
        one_apply_eq_self, frobeniusLinearMap_pow_apply, Nat.card_eq_fintype_card, sub_eq_zero]
    have hdvd_deg : f ∣ X ^ (minpoly F α).natDegree - 1 := by
      rw [hfix, Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F hα_int
    have hpoly_dvd_deg : PaperLib.Polynomial.polyOrder f ∣ (minpoly F α).natDegree :=
      (PaperLib.Polynomial.dvd_X_pow_sub_one_iff_polyOrder_dvd hf0 hf_const _).mp hdvd_deg
    have hpow_poly : α ^ (Fintype.card F ^ PaperLib.Polynomial.polyOrder f) = α := by
      rw [← Nat.card_eq_fintype_card, ← hfix]
      exact PaperLib.Polynomial.dvd_X_pow_polyOrder_sub_one f
    have hq_pos : 0 < Nat.card F ^ PaperLib.Polynomial.polyOrder f := pow_pos Nat.card_pos _
    have hsub_zero : α ^ (Nat.card F ^ PaperLib.Polynomial.polyOrder f - 1) - 1 = 0 := by
      apply mul_right_cancel₀ hα0
      rw [sub_mul, one_mul, zero_mul, ← pow_succ, Nat.sub_add_cancel hq_pos,
        Nat.card_eq_fintype_card, hpow_poly, sub_self]
    have hroot :
        aeval α (X ^ (Nat.card F ^ PaperLib.Polynomial.polyOrder f - 1) - 1 : F[X]) = 0 := by
      rw [map_sub, aeval_X_pow, map_one]
      exact hsub_zero
    have hmin_dvd : minpoly F α ∣ X ^ (Nat.card F ^ PaperLib.Polynomial.polyOrder f - 1) - 1 :=
      minpoly.dvd F α hroot
    have hX_pow_sub : minpoly F α ∣ X ^ (Nat.card F ^ PaperLib.Polynomial.polyOrder f) - X := by
      have hmul : (X ^ (Nat.card F ^ PaperLib.Polynomial.polyOrder f - 1) - 1 : F[X]) * X =
          X ^ (Nat.card F ^ PaperLib.Polynomial.polyOrder f) - X := by
        rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hq_pos]
      rw [← hmul]
      exact dvd_mul_of_dvd_left hmin_dvd X
    have hdeg_dvd_poly : (minpoly F α).natDegree ∣ PaperLib.Polynomial.polyOrder f :=
      (minpoly.irreducible hα_int).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hX_pow_sub
    exact Nat.dvd_antisymm hdeg_dvd_poly hpoly_dvd_deg

end DegreeOrderBridge

end PaperLib.FiniteField

/-! ### 5. Polynomial $k$-Normality and Normal Polynomials -/

namespace PaperLib.Polynomial

section PolynomialKNormal

variable (F : Type*) [Field F] [Finite F]

/-- A polynomial `f : F[X]` over a finite field `F` is `k`-normal if it is monic, irreducible,
satisfies `k ≤ f.natDegree`, and `(fqOrder F f).natDegree = f.natDegree - k`. -/
def IsKNormal (k : ℕ) (f : F[X]) : Prop :=
  f.Monic ∧ Irreducible f ∧ k ≤ f.natDegree ∧ (fqOrder F f).natDegree = f.natDegree - k

/-- Unfolding identity for `PaperLib.Polynomial.IsKNormal`. -/
theorem isKNormal_def (k : ℕ) (f : F[X]) :
    IsKNormal F k f =
      (f.Monic ∧ Irreducible f ∧ k ≤ f.natDegree ∧ (fqOrder F f).natDegree = f.natDegree - k) := by
  rfl

/-- Characterization of `PaperLib.Polynomial.IsKNormal`. -/
@[grind =]
theorem isKNormal_iff {k : ℕ} {f : F[X]} :
    IsKNormal F k f ↔
      f.Monic ∧ Irreducible f ∧ k ≤ f.natDegree ∧ (fqOrder F f).natDegree = f.natDegree - k := by
  rw [isKNormal_def]

/-- For a monic irreducible polynomial `f : F[X]`, `PaperLib.Polynomial.IsKNormal F k f` holds if
and only if `AdjoinRoot.root f` is `k`-normal over `F` in `AdjoinRoot f`. -/
theorem isKNormal_iff_adjoinRoot {k : ℕ} {f : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) :
    IsKNormal F k f ↔
      (have _ : Fact (Irreducible f) := ⟨hf_irr⟩
       have _ : Module.Finite F (AdjoinRoot f) := hf_mon.finite_adjoinRoot
       have _ : Finite (AdjoinRoot f) := Module.finite_of_finite F
       FiniteField.IsKNormal F k (AdjoinRoot.root f)) := by
  have _ : Fact (Irreducible f) := ⟨hf_irr⟩
  have _ : Module.Finite F (AdjoinRoot f) := hf_mon.finite_adjoinRoot
  have _ : Finite (AdjoinRoot f) := Module.finite_of_finite F
  have hfin : Module.finrank F (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hord : fqOrder F f = FiniteField.fqOrder F (AdjoinRoot.root f) :=
    fqOrder_irreducible_eq hf_irr (by simp)
  rw [isKNormal_iff, FiniteField.isKNormal_iff, hfin, hord]
  exact ⟨fun ⟨_, _, hk, hd⟩ ↦ ⟨hk, hd⟩, fun ⟨hk, hd⟩ ↦ ⟨hf_mon, hf_irr, hk, hd⟩⟩

/-- If `f : F[X]` is monic and irreducible and `α : E` is a root of `f` in a finite extension
`E / F` with `Module.finrank F E = f.natDegree`, then `f` is `k`-normal over `F` if and only if
`α` is `k`-normal over `F`. -/
theorem isKNormal_iff_root {E : Type*} [Field E] [Algebra F E] {k : ℕ} {f : F[X]}
    (hf_mon : f.Monic) (hf_irr : Irreducible f) (hdeg : Module.finrank F E = f.natDegree)
    {α : E} (hroot : aeval α f = 0) :
    IsKNormal F k f ↔ FiniteField.IsKNormal F k α := by
  have hord : fqOrder F f = FiniteField.fqOrder F α := fqOrder_irreducible_eq hf_irr hroot
  rw [isKNormal_iff, FiniteField.isKNormal_iff, hdeg, hord]
  exact ⟨fun ⟨_, _, hk, hd⟩ ↦ ⟨hk, hd⟩, fun ⟨hk, hd⟩ ↦ ⟨hf_mon, hf_irr, hk, hd⟩⟩

/-- A polynomial `f : F[X]` over a finite field `F` is a normal polynomial if it is `0`-normal. -/
def IsNormalPoly (f : F[X]) : Prop :=
  IsKNormal F 0 f

/-- Unfolding identity for `PaperLib.Polynomial.IsNormalPoly`. -/
theorem isNormalPoly_def (f : F[X]) : IsNormalPoly F f = IsKNormal F 0 f := by
  rfl

/-- Characterization of `PaperLib.Polynomial.IsNormalPoly`. -/
@[grind =]
theorem isNormalPoly_iff {f : F[X]} :
    IsNormalPoly F f ↔ f.Monic ∧ Irreducible f ∧ (fqOrder F f).natDegree = f.natDegree := by
  simp [isNormalPoly_def, isKNormal_iff]

private lemma natDegree_fqOrder_le {f : F[X]} (hf : f ≠ 0) :
    (fqOrder F f).natDegree ≤ f.natDegree := by
  classical
  let _ := Fintype.ofFinite F
  have _ : Module.Finite F (AdjoinRoot (normalize f)) := (monic_normalize hf).finite_adjoinRoot
  have hfin : Module.Finite F (F[X] ⧸ Ideal.span {f}) := by
    let e : (F[X] ⧸ Ideal.span {f}) ≃ₗ[F] AdjoinRoot (normalize f) :=
      (Submodule.quotEquivOfEq (Ideal.span {f}) (Ideal.span {normalize f})
        (Ideal.span_singleton_eq_span_singleton.mpr
          (normalize_associated f).symm)).restrictScalars F
    exact Module.Finite.equiv e.symm
  rw [fqOrder_of_ne_zero hf, FiniteField.natDegree_fqOrder_eq_finrank_krylovSubmodule]
  exact (Submodule.finrank_le _).trans finrank_quotient_span_eq_natDegree.le

private lemma fqOrder_dvd_of_dvd {g f : F[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    fqOrder F g ∣ fqOrder F f := by
  have hg : g ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ hgf))
  exact (dvd_qLinearizedMap_iff_fqOrder_dvd hg).mp (hgf.trans (dvd_qLinearizedMap_fqOrder hf))

omit [Finite F] in
private lemma natDegree_lcm_le_add_natDegree [DecidableEq F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (gcd a b).natDegree + (lcm a b).natDegree = a.natDegree + b.natDegree := by
  have hgcd : gcd a b ≠ 0 := fun h0 ↦ ha (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left a b))
  obtain ⟨u, hu⟩ := GCDMonoid.gcd_mul_lcm a b
  have hlcm : lcm a b ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hu
    exact mul_ne_zero ha hb hu.symm
  rw [← natDegree_mul hgcd hlcm, ← natDegree_mul ha hb, ← hu,
    natDegree_mul (mul_ne_zero hgcd hlcm) u.ne_zero,
    natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

private lemma natDegree_fqOrder_lt_of_squarefree_of_not_irreducible :
    ∀ n : ℕ, ∀ u : F[X], u.natDegree = n → u ≠ 0 → 1 ≤ u.natDegree →
      Squarefree u → ¬ Irreducible u → (fqOrder F u).natDegree < u.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro u rfl hu0 hu_deg hu_sq hu_nirr
    classical
    have hu_nu : ¬ IsUnit u := fun h ↦ by
      have := natDegree_eq_zero_of_isUnit h
      omega
    obtain ⟨p, hp_irr, hpw⟩ := WfDvdMonoid.exists_irreducible_factor hu_nu hu0
    obtain ⟨w, rfl⟩ := hpw
    have hp0 : p ≠ 0 := hp_irr.ne_zero
    have hw0 : w ≠ 0 := right_ne_zero_of_mul hu0
    have hw_nu : ¬ IsUnit w := fun h ↦
      hu_nirr ((associated_mul_unit_left p w h).symm.irreducible hp_irr)
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra h0
      have hdeg0 : p.natDegree = 0 := by omega
      have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : p.coeff 0 ≠ 0 := fun hz ↦ hp0 (by rw [hpC, hz, C_0])
      exact hp_irr.not_isUnit (by rw [hpC]; exact isUnit_C.mpr (Ne.isUnit hc0))
    have hw_deg : 1 ≤ w.natDegree := by
      by_contra h0
      have hdeg0 : w.natDegree = 0 := by omega
      have hwC : w = C (w.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : w.coeff 0 ≠ 0 := fun hz ↦ hw0 (by rw [hwC, hz, C_0])
      exact hw_nu (by rw [hwC]; exact isUnit_C.mpr (Ne.isUnit hc0))
    have hmul_deg : (p * w).natDegree = p.natDegree + w.natDegree := natDegree_mul hp0 hw0
    have hnot_dvd : ¬ p ∣ w := fun hdiv ↦
      hp_irr.not_isUnit (hu_sq p (mul_dvd_mul_left p hdiv))
    have hcop : IsCoprime p w := (hp_irr.isCoprime_or_dvd w).resolve_right hnot_dvd
    have hw_sq : Squarefree w := hu_sq.squarefree_of_dvd (dvd_mul_left w p)
    have hord_mul : fqOrder F (p * w) = lcm (fqOrder F p) (fqOrder F w) :=
      fqOrder_mul_of_isCoprime hp0 hw0 hcop
    have hp_ord_ne : fqOrder F p ≠ 0 := (fqOrder_monic hp0).ne_zero
    have hw_ord_ne : fqOrder F w ≠ 0 := (fqOrder_monic hw0).ne_zero
    have hdeg_sum := natDegree_lcm_le_add_natDegree F hp_ord_ne hw_ord_ne
    have hp_le : (fqOrder F p).natDegree ≤ p.natDegree := natDegree_fqOrder_le F hp0
    have hw_le : (fqOrder F w).natDegree ≤ w.natDegree := natDegree_fqOrder_le F hw0
    by_cases hw_irr : Irreducible w
    · by_cases hlt : (fqOrder F p).natDegree < p.natDegree ∨ (fqOrder F w).natDegree < w.natDegree
      · rw [hord_mul, hmul_deg]
        rcases hlt with hp_lt | hw_lt
        · have : (lcm (fqOrder F p) (fqOrder F w)).natDegree ≤
              (fqOrder F p).natDegree + (fqOrder F w).natDegree := by omega
          omega
        · have : (lcm (fqOrder F p) (fqOrder F w)).natDegree ≤
              (fqOrder F p).natDegree + (fqOrder F w).natDegree := by omega
          omega
      · push Not at hlt
        have hp_eq_deg : (fqOrder F p).natDegree = p.natDegree := le_antisymm hp_le hlt.1
        have hw_eq_deg : (fqOrder F w).natDegree = w.natDegree := le_antisymm hw_le hlt.2
        have hp_ord_eq : fqOrder F p = X ^ p.natDegree - 1 := by
          refine (eq_of_monic_of_dvd_of_natDegree_le (fqOrder_monic hp0)
            (monic_X_pow_sub_one (by omega))
            (fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible hp_irr) ?_).symm
          rw [hp_eq_deg]
          simpa using (natDegree_X_pow_sub_C (n := p.natDegree) (1 : F)).le
        have hw_ord_eq : fqOrder F w = X ^ w.natDegree - 1 := by
          refine (eq_of_monic_of_dvd_of_natDegree_le (fqOrder_monic hw0)
            (monic_X_pow_sub_one (by omega))
            (fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible hw_irr) ?_).symm
          rw [hw_eq_deg]
          simpa using (natDegree_X_pow_sub_C (n := w.natDegree) (1 : F)).le
        have hX1_p : (X - 1 : F[X]) ∣ fqOrder F p := by
          rw [hp_ord_eq, ← tracePoly_mul_X_sub_one]
          exact dvd_mul_left _ _
        have hX1_w : (X - 1 : F[X]) ∣ fqOrder F w := by
          rw [hw_ord_eq, ← tracePoly_mul_X_sub_one]
          exact dvd_mul_left _ _
        have hX1_gcd : (X - 1 : F[X]) ∣ gcd (fqOrder F p) (fqOrder F w) :=
          dvd_gcd hX1_p hX1_w
        have hgcd_ne : gcd (fqOrder F p) (fqOrder F w) ≠ 0 :=
          fun h0 ↦ hp_ord_ne (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left _ _))
        have hgcd_deg : 1 ≤ (gcd (fqOrder F p) (fqOrder F w)).natDegree := by
          have hle := Polynomial.natDegree_le_of_dvd hX1_gcd hgcd_ne
          rwa [show (X - 1 : F[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : F)] at hle
        rw [hord_mul, hmul_deg]
        omega
    · have hw_lt : (fqOrder F w).natDegree < w.natDegree :=
        ih w.natDegree (by omega) w rfl hw0 hw_deg hw_sq hw_irr
      rw [hord_mul, hmul_deg]
      omega

/-- A polynomial `f : F[X]` of positive degree `m` is normal over `F` if and only if `f` is monic
and `fqOrder F f = X ^ m - 1`. -/
theorem isNormalPoly_iff_fqOrder_eq {m : ℕ} (hm : 1 ≤ m) {f : F[X]} (hdeg : f.natDegree = m) :
    IsNormalPoly F f ↔ f.Monic ∧ fqOrder F f = X ^ m - 1 := by
  constructor
  · rintro h
    rcases (isNormalPoly_iff F).mp h with ⟨hf_mon, hf_irr, hord_deg⟩
    refine ⟨hf_mon, ?_⟩
    have hmon_L : (fqOrder F f).Monic := fqOrder_monic hf_irr.ne_zero
    have hmon_R : (X ^ m - 1 : F[X]).Monic := monic_X_pow_sub_one (by omega)
    have hdvd : fqOrder F f ∣ X ^ m - 1 := by
      rw [← hdeg]
      exact fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible hf_irr
    have hdeg_R : (X ^ m - 1 : F[X]).natDegree = m := by
      simpa using natDegree_X_pow_sub_C (n := m) (1 : F)
    exact (eq_of_monic_of_dvd_of_natDegree_le hmon_L hmon_R hdvd
      (by rw [hord_deg, hdeg, hdeg_R])).symm
  · rintro ⟨hf_mon, hord⟩
    have hf0 : f ≠ 0 := hf_mon.ne_zero
    have hord_deg : (fqOrder F f).natDegree = f.natDegree := by
      rw [hord, hdeg]
      simpa using natDegree_X_pow_sub_C (n := m) (1 : F)
    refine (isNormalPoly_iff F).mpr ⟨hf_mon, ?_, hord_deg⟩
    by_contra hnirr
    have hsq : Squarefree f := by
      by_contra hnsq
      rw [Squarefree] at hnsq
      push Not at hnsq
      obtain ⟨x, hxx, hx_nu⟩ := hnsq
      have hx0 : x ≠ 0 := fun h0 ↦ hf0 (zero_dvd_iff.mp (by simpa [h0] using hxx))
      obtain ⟨p, hp_irr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hx_nu hx0
      have hp2_dvd : p ^ 2 ∣ f := (sq p ▸ mul_dvd_mul hpx hpx).trans hxx
      have hq : 2 ≤ Nat.card F ^ 1 := by rw [pow_one]; exact Finite.one_lt_card
      have hp2_ord : fqOrder F (p ^ 2) = fqOrder F p * X ^ 1 :=
        fqOrder_irreducible_pow hp_irr (by decide) hq fun s hs ↦ by interval_cases s; simp
      have hX_dvd : X ∣ fqOrder F f := by
        have h1 : X ∣ fqOrder F (p ^ 2) := by rw [hp2_ord, pow_one]; exact dvd_mul_left _ _
        exact h1.trans (fqOrder_dvd_of_dvd F hf0 hp2_dvd)
      rw [hord] at hX_dvd
      have h0 : eval (0 : F) (X ^ m - 1) = 0 := dvd_iff_isRoot.mp (by simpa using hX_dvd)
      have hm0 : m ≠ 0 := by omega
      simp [hm0] at h0
    have hlt := natDegree_fqOrder_lt_of_squarefree_of_not_irreducible F f.natDegree f rfl hf0
      (by omega) hsq hnirr
    omega
end PolynomialKNormal

end PaperLib.Polynomial

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

namespace PaperLib.FiniteField

open _root_.FiniteField

section Witnesses

/-- Positive witness: `1 : GaloisField 2 2` is `3`-primitive (order `1 = 3 / 3`). -/
theorem isRPrimitive_three_one_galoisField_two_two :
    IsRPrimitive 3 (1 : GaloisField 2 2) := by
  rw [isRPrimitive_iff, GaloisField.card 2 2 two_ne_zero]
  exact ⟨one_ne_zero, ⟨1, by decide⟩, by simp⟩

/-- Negative witness: `1 : GaloisField 2 2` is not `1`-primitive (order `1 ≠ 3`). -/
theorem not_isRPrimitive_one_one_galoisField_two_two :
    ¬ IsRPrimitive 1 (1 : GaloisField 2 2) := by
  rw [isRPrimitive_one_iff, GaloisField.card 2 2 two_ne_zero]
  simp

/-- Positive witness: `GaloisField 2 2` contains a `1`-primitive element (multiplicative
generator). -/
theorem exists_isRPrimitive_one_galoisField_two_two :
    ∃ α : GaloisField 2 2, IsRPrimitive 1 α := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  refine ⟨u, isRPrimitive_one_iff.mpr ⟨u.ne_zero, ?_⟩⟩
  rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units]

/-- Positive witness: `1 : GaloisField 2 2` is `1`-normal over `ZMod 2`. -/
theorem isKNormal_one_one_galoisField_two_two :
    IsKNormal (ZMod 2) 1 (1 : GaloisField 2 2) := by
  rw [isKNormal_iff, GaloisField.finrank 2 two_ne_zero, fqOrder_one_galoisField_two_two]
  simpa using Polynomial.natDegree_X_sub_C (1 : ZMod 2)

/-- Negative witness: `1 : GaloisField 2 2` is not `0`-normal over `ZMod 2`. -/
theorem not_isKNormal_zero_one_galoisField_two_two :
    ¬ IsKNormal (ZMod 2) 0 (1 : GaloisField 2 2) := by
  rw [isKNormal_iff, GaloisField.finrank 2 two_ne_zero, fqOrder_one_galoisField_two_two]
  have hdeg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ZMod 2)
  omega

/-- Positive witness: `GaloisField 2 2` contains a `0`-normal (normal) element over `ZMod 2`. -/
theorem exists_isKNormal_zero_galoisField_two_two :
    ∃ α : GaloisField 2 2, IsKNormal (ZMod 2) 0 α := by
  obtain ⟨α, hα⟩ := exists_isNormalElement (ZMod 2) (GaloisField 2 2)
  exact ⟨α, (isKNormal_zero_iff (ZMod 2)).mpr hα⟩

/-- Positive witness: `1 : GaloisField 2 2` is multiplicatively `1`-free. -/
theorem isMFree_one_one_galoisField_two_two :
    IsMFree 1 (1 : GaloisField 2 2) := by
  rw [isMFree_iff]
  exact ⟨one_ne_zero, one_dvd _, fun d hd _ _ ↦ Nat.dvd_one.mp hd⟩

/-- Negative witness: `1 : GaloisField 2 2` is not multiplicatively `3`-free (`1 ^ 3 = 1`). -/
theorem not_isMFree_three_one_galoisField_two_two :
    ¬ IsMFree 3 (1 : GaloisField 2 2) := by
  rw [isMFree_iff]
  intro ⟨_, _, h⟩
  exact absurd (h 3 dvd_rfl 1 (one_pow 3)) (by decide)

/-- Positive witness: `GaloisField 2 2` contains a multiplicatively `3`-free element (any
`1`-primitive element). -/
theorem exists_isMFree_three_galoisField_two_two :
    ∃ α : GaloisField 2 2, IsMFree 3 α := by
  obtain ⟨α, hα⟩ := exists_isRPrimitive_one_galoisField_two_two
  rcases isRPrimitive_one_iff.mp hα with ⟨hα0, hord⟩
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  rw [hcard] at hord
  refine ⟨α, isMFree_iff.mpr ⟨hα0, by rw [hcard], fun d hd β hβ ↦ ?_⟩⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with rfl | rfl
  · rfl
  · exfalso
    have hβ0 : β ≠ 0 := fun h0 ↦ hα0 (by rw [← hβ, h0, zero_pow (by decide)])
    have hpow3 : β ^ 3 = 1 := by
      let _ := Fintype.ofFinite (GaloisField 2 2)
      have h := _root_.FiniteField.pow_card_sub_one_eq_one β hβ0
      rwa [← Nat.card_eq_fintype_card, hcard] at h
    rw [hpow3] at hβ
    rw [← hβ, orderOf_one] at hord
    omega

/-- Positive witness: `GaloisField 2 2` contains an `(X ^ 2 - 1)`-free element over `ZMod 2`. -/
theorem exists_isGFree_X_sq_sub_one_galoisField_two_two :
    ∃ α : GaloisField 2 2, IsGFree (ZMod 2) (X ^ 2 - 1) α := by
  obtain ⟨α, hα⟩ := exists_fqOrder_eq_X_sq_sub_one_galoisField_two_two
  refine ⟨α, (isGFree_iff (ZMod 2)).mpr
    ⟨by rw [GaloisField.finrank 2 two_ne_zero], fun h hh_mon hh_dvd β hβ ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := hh_dvd
  have hβ' : Polynomial.aeval (frobeniusLinearMap (ZMod 2) (GaloisField 2 2)) h β = α := by
    convert hβ
  have h0 : Polynomial.aeval (frobeniusLinearMap (ZMod 2) (GaloisField 2 2)) g α = 0 := by
    have hmin := minpoly_frobeniusLinearMap (ZMod 2) (GaloisField 2 2)
    rw [GaloisField.finrank 2 two_ne_zero] at hmin
    rw [← hβ', ← mul_apply_eq_comp, ← map_mul, mul_comm g h, ← hg, ← hmin, minpoly.aeval,
      LinearMap.zero_apply]
  have hdvd_g : X ^ 2 - 1 ∣ g := by
    rw [← hα]
    exact fqOrder_dvd_iff.mpr h0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ X_pow_sub_C_ne_zero (by decide) 1)
  have hdeg_sum : (X ^ 2 - 1 : (ZMod 2)[X]).natDegree = h.natDegree + g.natDegree := by
    rw [hg, natDegree_mul hh_mon.ne_zero hg0]
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_g hg0
  have hdeg_h : h.natDegree = 0 := by omega
  exact hh_mon.natDegree_eq_zero.mp hdeg_h

/-- Negative witness: `0 : GaloisField 2 2` is not `(X ^ 2 - 1)`-free over `ZMod 2`. -/
theorem not_isGFree_X_sq_sub_one_zero_galoisField_two_two :
    ¬ IsGFree (ZMod 2) (X ^ 2 - 1) (0 : GaloisField 2 2) := by
  rw [isGFree_iff, GaloisField.finrank 2 two_ne_zero]
  intro ⟨_, h⟩
  have h1 : (X - 1 : (ZMod 2)[X]) = 1 :=
    h (X - 1) (by simpa using monic_X_sub_C (1 : ZMod 2))
      ⟨X + 1, by ring⟩ 0 (by simp)
  have hdeg := congrArg Polynomial.natDegree h1
  have h1deg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ZMod 2)
  rw [h1deg, natDegree_one] at hdeg
  omega

end Witnesses

end PaperLib.FiniteField

namespace PaperLib.Polynomial

section Witnesses

/-- Positive witness: `X + 1 : (ZMod 2)[X]` is a normal polynomial over `ZMod 2`. -/
theorem isNormalPoly_X_add_one_zmod_two :
    IsNormalPoly (ZMod 2) (X + 1 : (ZMod 2)[X]) := by
  have hirr : Irreducible (X + 1 : (ZMod 2)[X]) :=
    irreducible_of_degree_eq_one (by simpa using degree_X_add_C (1 : ZMod 2))
  have hdeg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    simp
  have hroot : aeval (1 : ZMod 2) (X + 1 : (ZMod 2)[X]) = 0 := by
    rw [map_add, aeval_X, map_one]; decide
  have hord : fqOrder (ZMod 2) (X + 1 : (ZMod 2)[X]) = X - 1 := by
    rw [fqOrder_irreducible_eq hirr hroot]
    exact FiniteField.fqOrder_of_field_ne_zero one_ne_zero
  rw [isNormalPoly_iff_fqOrder_eq (ZMod 2) (le_refl 1) hdeg]
  exact ⟨monic_X_add_C (1 : ZMod 2), by simp [hord]⟩

/-- Positive witness: `X : (ZMod 2)[X]` is `1`-normal over `ZMod 2`. -/
theorem isKNormal_one_X_zmod_two :
    IsKNormal (ZMod 2) 1 (X : (ZMod 2)[X]) := by
  have hord : fqOrder (ZMod 2) (X : (ZMod 2)[X]) = 1 := by
    rw [fqOrder_irreducible_eq (α := (0 : ZMod 2)) irreducible_X (by simp),
      FiniteField.fqOrder_zero]
  rw [isKNormal_iff]
  refine ⟨monic_X, irreducible_X, by simp, ?_⟩
  simp [hord]

/-- Negative witness: `X : (ZMod 2)[X]` is not a normal polynomial over `ZMod 2`. -/
theorem not_isNormalPoly_X_zmod_two :
    ¬ IsNormalPoly (ZMod 2) (X : (ZMod 2)[X]) := by
  rw [isNormalPoly_iff]
  intro ⟨_, _, hdeg⟩
  have hord : fqOrder (ZMod 2) (X : (ZMod 2)[X]) = 1 := by
    rw [fqOrder_irreducible_eq (α := (0 : ZMod 2)) irreducible_X (by simp),
      FiniteField.fqOrder_zero]
  rw [hord, natDegree_one, natDegree_X] at hdeg
  omega

/-- Positive witness: `X ^ 2 + X + 1 : (ZMod 2)[X]` is a normal polynomial over `ZMod 2`. -/
theorem isNormalPoly_X_sq_add_X_add_one_zmod_two :
    IsNormalPoly (ZMod 2) (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hp_deg : p.natDegree = 2 := by
    rw [show p = X ^ 2 + (X + 1) by ring]; compute_degree!
  have hp_mon : p.Monic := by
    rw [show p = X ^ 2 + (X + 1) by ring]; exact monic_X_pow_add (by compute_degree!)
  have hp_irr : Irreducible p := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide) fun x hx ↦ ?_
    have hx01 : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
    rcases hx01 with rfl | rfl <;>
    · rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
      revert hx; decide
  have hdvd : fqOrder (ZMod 2) p ∣ X ^ 2 - 1 := by
    have h := fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible hp_irr
    rwa [hp_deg] at h
  have hord_ne1 : fqOrder (ZMod 2) p ≠ 1 := by
    intro h1
    have hL := dvd_qLinearizedMap_fqOrder hp_irr.ne_zero
    rw [h1, qLinearizedMap_one] at hL
    have hle := Polynomial.natDegree_le_of_dvd hL X_ne_zero
    rw [hp_deg, natDegree_X] at hle; omega
  have hord_neX1 : fqOrder (ZMod 2) p ≠ X - 1 := by
    intro hX1
    have hL := dvd_qLinearizedMap_fqOrder hp_irr.ne_zero
    rw [hX1, map_sub, qLinearizedMap_X, qLinearizedMap_one, Nat.card_zmod] at hL
    have _hle := Polynomial.natDegree_le_of_dvd hL (by
      intro h0; have := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff 1) h0; simp at this)
    have hL_deg : (X ^ 2 - X : (ZMod 2)[X]).natDegree = 2 := by
      rw [show (X ^ 2 - X : (ZMod 2)[X]) = X ^ 2 + (-X) by ring]; compute_degree!
    have heq := eq_of_monic_of_dvd_of_natDegree_le hp_mon
      (monic_X_pow_sub (by rw [degree_X]; decide)) hL (by omega)
    have hcoeff := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff 0) heq
    simp [p] at hcoeff
  have hord_eq : fqOrder (ZMod 2) p = X ^ 2 - 1 := by
    by_contra hne
    have hord_mon : (fqOrder (ZMod 2) p).Monic := fqOrder_monic hp_irr.ne_zero
    have hdeg_le : (fqOrder (ZMod 2) p).natDegree ≤ 2 := by
      have h2 := Polynomial.natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by decide) 1)
      rwa [show (X ^ 2 - 1 : (ZMod 2)[X]).natDegree = 2 by
        simpa using natDegree_X_pow_sub_C (n := 2) (1 : ZMod 2)] at h2
    have hdeg_lt : (fqOrder (ZMod 2) p).natDegree < 2 := by
      by_contra hge
      have _hdeg2 : (fqOrder (ZMod 2) p).natDegree = 2 := by omega
      have hdeg_X2 : (X ^ 2 - 1 : (ZMod 2)[X]).natDegree = 2 := by
        simpa using natDegree_X_pow_sub_C (n := 2) (1 : ZMod 2)
      exact hne (eq_of_monic_of_dvd_of_natDegree_le hord_mon (monic_X_pow_sub_one two_ne_zero)
        hdvd (by omega)).symm
    have hdeg_pos : 0 < (fqOrder (ZMod 2) p).natDegree := by
      by_contra h0; exact hord_ne1 (hord_mon.natDegree_eq_zero.mp (by omega))
    have hdeg1 : (fqOrder (ZMod 2) p).natDegree = 1 := by omega
    have hlc1 : (fqOrder (ZMod 2) p).coeff 1 = 1 := by
      simpa [hdeg1] using hord_mon.coeff_natDegree
    have hdiv_X1 : fqOrder (ZMod 2) p = X + C ((fqOrder (ZMod 2) p).coeff 0) := by
      rw [eq_X_add_C_of_natDegree_le_one hdeg1.le, hlc1, map_one, one_mul]; simp
    by_cases ha0 : (fqOrder (ZMod 2) p).coeff 0 = 0
    · rw [ha0, map_zero, add_zero] at hdiv_X1; rw [hdiv_X1] at hdvd
      have h0 := dvd_iff_isRoot.mp (by simpa using hdvd : X - C (0 : ZMod 2) ∣ X ^ 2 - 1)
      simp at h0
    · have ha1 : (fqOrder (ZMod 2) p).coeff 0 = 1 := by
        generalize hx : (fqOrder (ZMod 2) p).coeff 0 = x at ha0
        fin_cases x <;> [exact absurd rfl ha0; rfl]
      rw [ha1, map_one] at hdiv_X1
      exact hord_neX1 (hdiv_X1.trans (by
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        rw [sub_eq_add_neg, ← C_1, ← C_neg, hneg1]))
  exact (isNormalPoly_iff_fqOrder_eq (ZMod 2) (by decide) hp_deg).mpr ⟨hp_mon, hord_eq⟩

/-- Negative witness: `(X + 1) ^ 2 : (ZMod 2)[X]` is reducible and hence not a normal
polynomial over `ZMod 2`. -/
theorem not_isNormalPoly_X_add_one_sq_zmod_two :
    ¬ IsNormalPoly (ZMod 2) ((X + 1) ^ 2 : (ZMod 2)[X]) := by
  rw [isNormalPoly_iff]; intro ⟨_, hirr, _⟩; exact not_irreducible_pow (by decide) hirr
end Witnesses

end PaperLib.Polynomial
